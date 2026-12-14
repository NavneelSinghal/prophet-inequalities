module

public import ProphetSecretary.Proofs.Windows.StripMomentInduction
public import ProphetSecretary.Proofs.Windows.StripProfileBatch

/-! A moment receipt stores cumulative numerators, normalized pairs and
the scaled pairs read by the polynomial checks. Each cell checks both
cumulative increments and all 25 orders. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment
open Strip StripChord Strip.GridCost Single

def partialDot (z x y h : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (partialDot z x y h k)
      (Nat.mul (weights x y h k) (spread z (Nat.mul 96 (Nat.sub h k))))

theorem partialDot_eq (z x y h n : ℕ) :
    partialDot z x y h n =
      ∑ k ∈ Finset.range n, weights x y h k * spread z (96 * (h-k)) := by
  induction n with
  | zero => simp [partialDot]
  | succ n ih => rw [partialDot, ih, Finset.sum_range_succ]; rfl

def orderOK (x y m ds z w q h : ℕ) :=
  let s := partialDot z x y h (min (h+1) 5)
  let t := Nat.add (Nat.div (low s) 1000000000000) (cellT m y h)
  let u := Nat.add (up (Nat.add (middle s)
    (Nat.mul (Nat.sub 1000000000000 (high s)) (read48 z 48))) 1000000000000)
    (cellQ (Nat.sub y x) y ds h)
  Nat.beq (read48 w (Nat.mul 96 h)) t &&
  Nat.beq (read48 w (Nat.add (Nat.mul 96 h) 48)) u &&
  Nat.beq (read40 q (Nat.mul 80 h))
    (Nat.div (Nat.mul t (powDown y 8000000000000 h)) 1000000000000000) &&
  Nat.beq (read40 q (Nat.add (Nat.mul 80 h) 40))
    (up (Nat.mul u (powUp y 8000000000000 h)) 1000000000000000)

theorem orders_sound {x y m ds z w q : ℕ}
    (ok : spanOK (orderOK x y m ds z w q) 0 25 = true) :
    Update x y m ds z w ∧ Output y w q := by
  have he (h : ℕ) (hh : h ≤ 24) := Span.prove ok h (Nat.zero_le h) (Nat.lt_succ_of_le hh)
  constructor
  · intro h hh
    have hc := he h hh
    simp only [orderOK,partialDot_eq,Bool.and_eq_true,Nat.beq_eq] at hc
    exact hc.1.1
  · intro h hh
    have hc := he h hh
    simp only [orderOK,Bool.and_eq_true,Nat.beq_eq] at hc
    obtain ⟨⟨⟨ht,hu⟩,ht'⟩,hu'⟩ := hc
    rw [← ht] at ht'
    rw [← hu] at hu'
    exact ⟨ht',hu'⟩

structure Receipt where
  P : ℕ → ℕ
  D : ℕ → ℕ
  z : ℕ → ℕ
  q : ℕ → ℕ

namespace Receipt

def header (s : Receipt) :=
  Nat.beq (s.P 0) 0 && Nat.beq (s.D 0) 0 && Nat.beq (s.z 0) 0 && Nat.beq (s.q 0) 0

def check (s : Receipt) (p : Input) (i : ℕ) :=
  let j := Nat.add i 1
  decide ((s.P j : ℤ) = s.P i + (p.d.L i + p.d.L j)) &&
  decide ((s.D j : ℤ) = s.D i + p.weight i) &&
  spanOK (orderOK (s.P i) (s.P j) (Nat.add (ordinate p i) (Nat.mul 3 (ordinate p j)))
    (Nat.add (s.D i) (s.D j)) (s.z i) (s.z j) (s.q j)) 0 25

variable {s : Receipt} {p : Input} {r : Row} {n i : ℕ}

private theorem sums (h0 : s.header = true) (hc : Span (s.check p) 0 n) (hi : i ≤ n) :
    (s.P i : ℤ) = pairSum p.d.L i ∧ (s.D i : ℤ) = subtotal p.weight i := by
  induction i with
  | zero =>
    simp only [header,Bool.and_eq_true,Nat.beq_eq] at h0
    rw [h0.1.1.1,h0.1.1.2]
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨he,hf⟩ := ih (Nat.le_of_succ_le hi)
    have h := hc i (Nat.zero_le _) hi
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [pairSum_succ,subtotal,← he,← hf]
    exact h.1

theorem numerator_eq (h0 : s.header = true) (hc : Span (s.check p) 0 n) (hi : i ≤ n) :
    numerator p i = s.P i := by
  rw [numerator,← (sums h0 hc hi).1,Int.toNat_natCast]

theorem outputs (h0 : s.header = true) (hc : Span (s.check p) 0 n) (hi : i < n) :
    Updates p s.z i ∧ Output (numerator p (i+1)) (s.z (i+1)) (s.q (i+1)) := by
  have he : heightSum p i = s.D i + s.D (i+1) := by
    rw [heightSum,← (sums h0 hc hi.le).2,← (sums h0 hc hi).2,
      ← Nat.cast_add,Int.toNat_natCast]
  rw [Updates,numerator_eq h0 hc hi.le,numerator_eq h0 hc hi,he]
  have h := hc i (Nat.zero_le _) hi
  simp only [check,Bool.and_eq_true] at h
  exact orders_sound h.2

theorem output (h0 : s.header = true) (hc : Span (s.check p) 0 n) (hi : i ≤ n) :
    Output (numerator p i) (s.z i) (s.q i) := by
  cases i with
  | zero =>
    simp only [header,Bool.and_eq_true,Nat.beq_eq] at h0
    intro h _
    rw [h0.1.2,h0.2]
    simp only [read40,read48,Nat.shiftRight_eq',Nat.zero_shiftRight,
      Nat.land_eq,Nat.zero_and,zero_mul,Nat.zero_div]
    exact ⟨trivial,by decide⟩
  | succ i => exact (outputs h0 hc hi).2

theorem anchor (ha : (p.full r).valid) (h0 : s.header = true)
    (hc : Span (s.check p) 0 n) (hi : i ≤ n) (hu : i ≤ 4000)
    {b : ℝ} (hb : 0 ≤ b) (hm : b * s.P i ≤ 6400000000000) :
    let a := p.full r
    let Y := a.t i
    Positive a.p.L b Y ∧ Kernel.polyT 24 (lowerT (s.q i)) b ≤ Kernel.theta a b Y ∧
    Kernel.polyA 24 (lowerT (s.q i)) b ≤ mass a.p.L b Y ∧
    moment a.p a.p.L b Y ≤ Kernel.polyC 24 (upperQ (s.q i)) b := by
  have hz := h0
  simp only [header,Bool.and_eq_true,Nat.beq_eq] at hz
  rw [← numerator_eq h0 hc hi] at hm
  exact PackedMoment.anchor ha hz.1.2 hu
    (fun j hj => (outputs h0 hc (hj.trans_le hi)).1) (output h0 hc hi) hb hm

end Receipt
end Sharp.Windows.StripDP.PackedMoment
