module

public import ProphetSecretary.Proofs.Windows.StripKernelFee
public import ProphetSecretary.Proofs.Windows.StripNatPrefixEarly

/-! A row can reuse a price for both recurrences, and a kernel block
from a previous row of the same profile. Every lookup checks the time
and probability indices of the retrieved record. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set NatControl
open Sharp.Windows.Strip
set_option maxHeartbeats 600000

structure Ledger where
  n : ℕ
  ptr : ℕ → ℕ
  quoteAt : ℕ → PricePair

namespace Ledger
variable {p : Input} {row : Row} {t : Poly.Table} {s : PriceBook} {f : Ledger} {D : Bool}

def check (f : Ledger) (t : Poly.Table) (p : Input) (s : PriceBook) (i : ℕ) :=
  let z := t.cell (f.ptr i)
  decide (f.ptr i < t.n) && (f.quoteAt i).check p s z.a (z.e-1) z.l z.r

def bill (f : Ledger) (t : Poly.Table) (idx : ℕ → ℕ → ℕ) (a : ℕ) (b : Band) (k : ℕ) :=
  let i := idx a k
  decide (i < f.n) && billed (t.cell (f.ptr i)) (f.quoteAt i) a b k

structure Valid (f : Ledger) (t : Poly.Table) (p : Input) (row : Row) (s : PriceBook) : Prop where
  mesh : (p.full row).valid
  book : s.Valid p
  table : t.Valid (p.full row)
  verified : Span (f.check t p s) 0 f.n

theorem Valid.priced (h : f.Valid t p row s) {i : ℕ} (hi : i < f.n) :
    Priced p row (t.cell (f.ptr i)) (f.quoteAt i) s := by
  obtain ⟨hl,hc⟩ := Bool.and_eq_true_iff.mp (h.verified i (Nat.zero_le i) hi)
  exact ⟨h.mesh,h.book,h.table _ (of_decide_eq_true hl),hc⟩

private theorem Valid.atTime (h : f.Valid t p row s) {idx : ℕ → ℕ → ℕ}
    {bs : List Band} {e i j : ℕ} {u : Tick}
    (hg : ∀ b ∈ bs, b.gridOK b.n = true)
    (hc : feeRunOK (f.bill t idx) e bs = true) (hu : lookup e i bs = some u) (hj : 0 < j)
    (hw : (p.full row).u j ≤ u.b.pos u.b.n) :
    let c := u.b.readFee ((p.full row).u j) u.b.n
    (p.full row).charge D i j ≤ line u.v c.first c.last ∧
    c.credit ≤ u.b.s*(1-(p.full row).u j)*(p.full row).debit i j := by
  induction bs generalizing e with
  | nil => simp [lookup] at hu
  | cons b bs ih =>
    rw [feeRunOK,Bool.and_eq_true] at hc
    rw [lookup] at hu
    split at hu
    · exact ih (fun v hm => hg v (List.mem_cons_of_mem _ hm)) hc.2 hu
    next hlo =>
      split at hu
      next hhi =>
        cases hu
        have g := Band.grid_of_ok le_rfl (hg b List.mem_cons_self)
        have hblock : FeeBlock (p.full row) D (e-b.s) b := by
          intro k hk hkn g'
          obtain ⟨hl,hb⟩ := Bool.and_eq_true_iff.mp (g.fee_test hc.1 g' hk hkn)
          exact (h.priced (i:=idx (e-b.s) k) (of_decide_eq_true hl)).fee hb
        have hf := hblock.read rfl g hj hw (i-(e-b.s)) (by omega)
        rw [Nat.add_sub_of_le (le_of_not_gt hlo)] at hf
        exact hf
      next => contradiction

theorem Valid.fees (h : f.Valid t p row s) {idx : ℕ → ℕ → ℕ} {bs : List Band}
    (hg : ∀ b ∈ bs, b.gridOK b.n = true) (hc : NatControl.caps row D 4000 bs = true)
    (hw : feeRunOK (f.bill t idx) 4000 bs = true) : Fees (p.full row) D bs := by
  intro i _ u hu j hj hp
  exact h.atTime hg hw hu hj (NatControl.covers p hc hu hp)

def tailOK (f : Ledger) (t : Poly.Table) (i e : ℕ) (b : PrefixLine) :=
  let z := t.cell (f.ptr i)
  decide (i < f.n ∧ z.a = e-b.s ∧ z.e = e ∧ b.s ≤ e ∧ z.r = 1000) &&
    payPrefix z b.first b.last z.k2 z.s2 (f.quoteAt i).right

theorem Valid.tail (h : f.Valid t p row s) {i e : ℕ} {b : PrefixLine}
    (hc : f.tailOK t i e b = true) : b.upper (p.full row) e := by
  simp only [tailOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hi,ha,he,hs,hr⟩,hp⟩ := hc
  intro d hd
  have H := h.priced hi
  obtain ⟨hv,ht⟩ := block_coord (e-b.s) hd
  rw [Nat.sub_add_cancel hs,← ha,← he] at ht
  have hf := H.right (D:=true) (i:=e-b.s+d) (by omega) (by omega) (by rwa [← ha]) hv
    (payPrefix.sound hp)
  rw [hr] at hf
  exact hf

def forced (f : Ledger) (t : Poly.Table) (p : Input) (s : PriceBook) (idx : ℕ → ℕ) :
    ℕ → List PrefixLine → Bool
  | _, [] => true
  | e, b::bs =>
    (if e ≤ p.starIndex then b.early p s.areas e else f.tailOK t (idx e) e b) &&
      forced f t p s idx (e-b.s) bs

theorem Valid.prefixFees (h : f.Valid t p row s) {idx : ℕ → ℕ} {e : ℕ} {bs : List PrefixLine}
    (hc : f.forced t p s idx e bs = true) : PrefixFees (p.full row) e bs := by
  induction bs generalizing e with
  | nil => trivial
  | cons b bs ih =>
    rw [forced,Bool.and_eq_true] at hc
    refine ⟨?_,ih hc.2⟩
    split at hc
    · exact PrefixLine.early.sound h.mesh h.book.areas hc.1
    · exact h.tail hc.1

theorem block {test : ℕ → Band → ℕ → Bool} {e : ℕ} {b : Band} {bs : List Band}
    (ha : feeGridOK (test (e-b.s) b) b b.n = true)
    (hb : feeRunOK test (e-b.s) bs = true) : feeRunOK test e (b::bs) = true :=
  Bool.and_eq_true_iff.mpr ⟨ha,hb⟩

end Ledger
end Sharp.Windows.StripDP.Poly
