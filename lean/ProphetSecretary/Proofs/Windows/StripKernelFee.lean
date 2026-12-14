module

public import ProphetSecretary.Proofs.Windows.StripKernelCost
public import ProphetSecretary.Proofs.Windows.StripKernelTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the fees from the same recurrence columns used in the vertical
and horizontal checks. Consecutive probability indices require just the
right endpoint. A longer interval needs its three quadratic controls. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set NatControl
open Sharp.Windows.Strip TimeHinge
set_option maxHeartbeats 600000

variable {p : Input} {row : Row} {z : Poly.Strip} {D : Bool} {i j k : ℕ}
  {q : PricePair} {s : PriceBook} {b : NatControl.Band}

def singleOK (z : Poly.Strip) (q : PricePair) (b : NatControl.Band) (k : ℕ) :=
  let c := (b.bill k).read
  payPrefix z c.first c.last z.k2 z.s2 q.right &&
    (Nat.beq z.r 1000 || payCredit b k z.b2)

def tripleOK (z : Poly.Strip) (q : PricePair) (b : NatControl.Band) (k : ℕ) :=
  decide (2 ≤ k ∧ b.knot (k-2) = 2*z.l) &&
  payEnd z b (k-2) z.k0 z.s0 z.b0 q.left &&
  payMid z b (k-1) z.k1 z.s1 z.b1 q &&
  payEnd z b k z.k2 z.s2 z.b2 q.right

def billed (z : Poly.Strip) (q : PricePair) (base : ℕ) (b : NatControl.Band) (k : ℕ) :=
  decide (z.a = base ∧ z.e = base+b.s ∧ b.knot k = 2*z.r) &&
    if b.right k = 0 then singleOK z q b k else tripleOK z q b k

theorem Priced.single (h : Priced p row z q s) (he : z.e = z.a+b.s)
    (hx : b.knot k = 2*z.r) (ho : singleOK z q b k = true) :
    FeePoint (p.full row) D b z.a z.r (b.fee k) := by
  intro d hd
  obtain ⟨hv,ht⟩ := block_coord z.a hd
  rw [← he] at ht
  have ha := Nat.le_add_right z.a d
  have hi : z.a+d ≤ z.e-1 := by omega
  simp only [singleOK,Bool.and_eq_true,Bool.or_eq_true] at ho
  refine ⟨h.right ha hi ht hv (payPrefix.sound ho.1),?_⟩
  rcases ho.2 with heq|hp
  · have hr := Nat.beq_eq.mp heq
    rw [hr] at hx ⊢
    have hu : (p.full row).u 1000 = 1 := by
      change ((1000:ℕ):ℝ) / ↑(1000:ℕ) = 1
      norm_num
    rw [hu]
    norm_num [Band.fee,Integer.Bill.read,Integer.prob,hx]
  · have H := h.complete.range.1
    have hw : (p.full row).u z.r = line 1 (PackedPrice.prob z.l) (PackedPrice.prob z.r) := by
      simp [line]
      change (z.r:ℝ)/↑(1000:ℕ) = (z.r:ℝ)/1000
      rw [Nat.cast_ofNat]
    have hc : (b.fee k).credit ≤ b.s*z.debit 1 := by
      simpa [Strip.debit,square] using payCredit.sound hp
    exact (h.complete.bound (D:=D) ⟨zero_le_one,le_rfl⟩ ha hi (H.1.trans H.2.1) H.2.2 hw
      (Nat.cast_nonneg _) hc).2

private theorem pos_eq {j : ℕ} (hj : b.knot k = 2*j) :
    b.pos k = PackedPrice.prob j := by
  unfold Band.pos Integer.prob PackedPrice.prob
  rw [hj]
  push_cast
  ring

theorem Priced.triple (h : Priced p row z q s) (he : z.e = z.a+b.s)
    (hx : b.knot k = 2*z.r) (ho : tripleOK z q b k = true) (hl : z.l < j) (hr : j ≤ z.r) :
    FeePoint (p.full row) D b z.a j (b.chargeAt (k-2) ((p.full row).u j)) := by
  simp only [tripleOK,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨⟨⟨⟨hk,hy⟩,h₀⟩,h₁⟩,h₂⟩ := ho
  let x := (p.full row).u j
  let u := (x-b.pos (k-2))/(b.pos k-b.pos (k-2))
  have xx : x = (j:ℝ)/1000 := by
    change (j:ℝ)/↑(1000:ℕ) = _
    rw [Nat.cast_ofNat]
  have h₀x : b.pos (k-2) < x := by
    rw [xx,pos_eq hy]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hl) (by norm_num)
  have h₁x : x ≤ b.pos k := by
    rw [xx,pos_eq hx]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by norm_num)
  have hm := sub_pos.mpr (h₀x.trans_le h₁x)
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₀x.le) hm.le,
      (div_le_one hm).mpr (sub_le_sub h₁x le_rfl)⟩
  have hw : x = line u (PackedPrice.prob z.l) (PackedPrice.prob z.r) := by
    rw [← pos_eq hy,← pos_eq hx,line]
    have haux : u*(b.pos k-b.pos (k-2)) = x-b.pos (k-2) := div_mul_cancel₀ _ hm.ne'
    linarith only [haux]
  intro d hd
  obtain ⟨hv,ht⟩ := block_coord z.a hd
  rw [← he] at ht
  rw [Band.chargeAt,show k-2+2 = k by omega,show k-2+1 = k-1 by omega]
  exact h.inside hu (Nat.le_add_right _ _) (by omega) ((Nat.zero_le _).trans_lt hl)
    (hr.trans h.complete.range.1.2.2) hw ht hv (Nat.cast_nonneg _)
    (payEnd.sound h₀) (payMid.sound h₁) (payEnd.sound h₂)

theorem Priced.fee (h : Priced p row z q s) (hc : billed z q i b k = true) :
    FeeKnot (p.full row) D i b k := by
  simp only [billed,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨rfl,he,hx⟩,ho⟩ := hc
  unfold FeeKnot
  split
  next hf =>
    rw [ite_eq_left hf] at ho
    rw [show b.knot k/2 = z.r by omega]
    exact h.single he hx ho
  next hf =>
    rw [ite_eq_right hf] at ho
    intro j hl hr
    have ht := ho
    simp only [tripleOK,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hy := ht.1.1.1.2
    exact h.triple he hx ho (by omega) (by omega)

end Sharp.Windows.StripDP.Poly
