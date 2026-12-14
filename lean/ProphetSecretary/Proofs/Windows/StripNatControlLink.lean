module

public import ProphetSecretary.Proofs.Windows.StripNatControlBatch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A list is read in the order of the backwards recurrence. At its first
block the terminal values are zero. At each subsequent block the previous
probability grid is a prefix of the new one. Beyond its cap the factor is
constant and the amount follows the affine extension. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Integer

namespace Band

def zeroOK (b : Band) (j : ℕ) :=
  Nat.beq (b.entry j).tail Q && Nat.beq (b.entry j).g H

def matchOK (b p : Band) (j : ℕ) :=
  if Nat.ble j p.n then
    Nat.beq (b.knot j) (p.knot j) &&
    (Nat.beq j 0 || Nat.beq (b.right j) (p.right j)) &&
    Nat.beq (b.entry j).tail (p.entry j).top && Nat.beq (b.entry j).g (p.entry j).f
  else
    let c := (p.entry p.n).read
    decide (p.knot p.n < b.knot j ∧ (b.entry j).read.g = c.f ∧
      (b.entry j).read.tail = c.top - ((b.knot j:ℤ) - p.knot p.n)*b.h*c.f)

def linkOK (b : Band) (later : Option Band) :=
  Nat.beq (Nat.add b.l (Nat.mul b.s (Nat.sub b.h b.B))) b.h &&
  match later with
  | none => (List.range (b.n+1)).all b.zeroOK
  | some p => Nat.beq b.h p.l && Nat.ble p.n b.n && (List.range (b.n+1)).all (b.matchOK p)

def Matches (b p : Band) (j : ℕ) :=
  if j ≤ p.n then
    b.knot j = p.knot j ∧ (j ≠ 0 → b.right j = p.right j) ∧
    (b.column j).tail = (p.column j).top ∧ (b.column j).g = (p.column j).f
  else
    p.knot p.n < b.knot j ∧ (b.column j).g = (p.column p.n).f ∧
    (b.column j).tail = (p.column p.n).top -
      (b.pos j - p.pos p.n)*weight b.h*(p.column p.n).f

def Linked (b : Band) (later : Option Band) :=
  b.l + b.s*(b.h-b.B) = b.h ∧
  match later with
  | none => ∀ j ≤ b.n, (b.column j).tail = 0 ∧ (b.column j).g = 0
  | some p => b.h = p.l ∧ p.n ≤ b.n ∧ ∀ j ≤ b.n, b.Matches p j

private theorem match_sound {b p : Band} {j : ℕ} (hm : b.matchOK p j = true) :
    b.Matches p j := by
  simp only [matchOK,Nat.ble_eq] at hm
  unfold Matches
  split
  next hj =>
    rw [ite_eq_left hj] at hm
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hm
    obtain ⟨⟨⟨hx,hr⟩,ha⟩,hf⟩ := hm
    exact ⟨hx,hr.resolve_left,by simp [column,Col.read,Entry.read,ha],
      by simp [column,Col.read,Entry.read,hf]⟩
  next hj =>
    rw [ite_eq_right hj] at hm
    obtain ⟨hx,hf,ha⟩ := of_decide_eq_true hm
    refine ⟨hx,congrArg factor hf,?_⟩
    simp only [column,Col.read,ha,price,pos,Integer.prob,weight,factor]
    push_cast
    ring

theorem linked {b : Band} {later : Option Band} (h : b.linkOK later = true) :
    b.Linked later := by
  rw [linkOK.eq_def,Bool.and_eq_true,Nat.beq_eq] at h
  refine ⟨h.1,?_⟩
  have ht := h.2
  cases later with
  | none =>
    simp only [List.all_eq_true,List.mem_range,Nat.lt_succ_iff] at ht
    intro j hj
    have he := ht j hj
    simp only [zeroOK,Bool.and_eq_true,Nat.beq_eq] at he
    simp [column,Col.read,Entry.read,he.1,he.2,price,factor]
  | some p =>
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,List.all_eq_true,List.mem_range,
      Nat.lt_succ_iff] at ht
    exact ⟨ht.1.1,ht.1.2,fun j hj => match_sound (ht.2 j hj)⟩

/-- At the initial time the cumulative weight is zero. Extending an
amount above the last knot therefore leaves that amount unchanged. -/
def initialOK (b : Band) (bound : ℤ) := decide (
  b.l = 0 ∧ (b.entry b.n).read.top ≤ bound*4000*2000*2^43)

theorem initial {b : Band} {bound : ℤ} (h : b.initialOK bound = true) :
    b.l = 0 ∧ (b.column b.n).top / 4000 ≤ (bound:ℝ)/10^9 := by
  obtain ⟨hl,ht⟩ := of_decide_eq_true h
  refine ⟨hl,?_⟩
  have h' := (Int.cast_le (R:=ℝ)).mpr ht
  push_cast at h'
  simp only [column,Col.read,price]
  linarith only [h']

end Band

/-- The first index counts the time cells left to check. The second
remembers the already checked block immediately to the right. -/
inductive Run (bound : ℤ) : ℕ → Option Band → List Band → Prop where
  | initial {b : Band} (hl : b.l = 0)
      (ha : (b.column b.n).top / 4000 ≤ (bound:ℝ)/10^9) : Run bound 0 (some b) []
  | step {e : ℕ} {later : Option Band} {b : Band} {bs : List Band}
      (hv : b.Valid) (hk : b.Linked later) (hs : b.s ≤ e)
      (rest : Run bound (e-b.s) (some b) bs) : Run bound e later (b::bs)

variable {bound : ℤ} {b : Band} {e : ℕ} {later : Option Band} {bs : List Band}

theorem done (h : b.initialOK bound = true) : Run bound 0 (some b) [] :=
  .initial (Band.initial h).1 (Band.initial h).2

theorem advance (hb : b.ok = true) (hk : b.linkOK later = true) (hs : b.s ≤ e)
    (rest : Run bound (e-b.s) (some b) bs) : Run bound e later (b::bs) :=
  .step (Band.valid hb) (Band.linked hk) hs rest

end Sharp.Windows.StripDP.NatControl
