module

public import ProphetSecretary.Proofs.Windows.StripDiscountPass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Check the cumulative sums for the discount in batches. The moment test
uses the positive common denominator of both terms in the comparison. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord

/-- Every column starts at zero. `L` and `U` sum adjacent pairs, `H` sums
the old weights, and `A` and `B` record the two moments. The last three
columns sum the upper, lower and mass estimates respectively. -/
structure DiscountReceipt where
  L : ℕ → ℤ
  U : ℕ → ℤ
  H : ℕ → ℤ
  A : ℕ → ℤ
  B : ℕ → ℤ
  X : ℕ → ℤ
  Y : ℕ → ℤ
  Z : ℕ → ℤ

namespace DiscountReceipt

def step (s : DiscountReceipt) (d : DiscountTable) (p : Input) (k : ℕ) := decide (
  s.L (k+1) = s.L k + (p.d.L k + p.d.L (k+1)) ∧
  s.U (k+1) = s.U k + (p.d.U k + p.d.U (k+1)) ∧
  s.Y (k+1) = s.Y k + d.lower k ∧ s.Z (k+1) = s.Z k + d.mass k ∧
  (k < d.i → s.H (k+1) = s.H k + d.old k ∧
    s.A (k+1) = s.A k + d.w k ∧
    s.B (k+1) = s.B k + d.w k * (2*s.H k + d.old k) ∧
    s.X (k+1) = s.X k + d.upper k))

def zAt (f : ℕ → ℤ) (j k : ℕ) : ℚ := 1 - ((f j - f k : ℤ) : ℚ)/(8000*S)

def header (s : DiscountReceipt) (d : DiscountTable) (p : Input) := decide (
  s.L 0 = 0 ∧ s.U 0 = 0 ∧ s.H 0 = 0 ∧ s.A 0 = 0 ∧ s.B 0 = 0 ∧
  s.X 0 = 0 ∧ s.Y 0 = 0 ∧ s.Z 0 = 0 ∧
  d.i ≤ d.j ∧ d.j ≤ 4000 ∧ 0 < d.D ∧ 0 < zAt s.U d.j 0 ∧
  (s.X d.i : ℚ)/(4000*S) ≤ star p ∧ star p ≤ (s.Y d.j : ℚ)/(4000*S) ∧
  1+q p.d.U d.i * ((s.Z d.j : ℚ)/(4000*S)) ≤ d.denom ∧ 0 ≤ d.scale)

def upperItem (s : DiscountReceipt) (d : DiscountTable) (_p : Input) (k : ℕ) :=
  decide (1/zAt s.U d.i k ≤ q d.upper k)

def lowerItem (s : DiscountReceipt) (d : DiscountTable) (_p : Input) (k : ℕ) :=
  decide (q d.lower k ≤ 1/zAt s.L d.j (k+1))

def massItem (s : DiscountReceipt) (d : DiscountTable) (_p : Input) (k : ℕ) :=
  decide (1/(zAt s.U d.j k)^2 ≤ q d.mass k)

def weightItem (s : DiscountReceipt) (d : DiscountTable) (p : Input) (k : ℕ) := decide (
  0 ≤ q d.w k ∧ q d.w k ≤ 1/(zAt s.L d.i (k+1))^2 ∧
  d.scale*q d.old k ≤ q p.weight k)

/-- Common numerator for the gap plus the scaled cross term. -/
def numerator (al bl ar br h l : ℤ) :=
  (2*al*h-bl)*(4000*S)*S + l*(al*br-bl*ar)

def pointOK (s : DiscountReceipt) (d : DiscountTable) (p : Input) (k : ℕ) :=
  decide (p.ratio k ≤ 0) || (decide (k < d.i) && decide (
    p.ratio k * (d.D*2*(4000*S)^3) ≤ d.c * max 0
      (numerator (s.A k - s.A 0) (s.B k - s.B 0)
        (s.A d.i - s.A (k+1)) (s.B d.i - s.B (k+1)) (s.H d.i) (p.d.L d.j))))

structure Bounds (s : DiscountReceipt) (d : DiscountTable) (p : Input) : Prop where
  ok : s.header d p = true
  upper : Span (s.upperItem d p) 0 d.i
  lower : Span (s.lowerItem d p) 0 d.j
  mass : Span (s.massItem d p) 0 d.j
  weights : Span (s.weightItem d p) 0 d.i
  points : Span (s.pointOK d p) 0 4000
  steps : Span (s.step d p) 0 d.j

private theorem sums {f w : ℕ → ℤ} {n : ℕ} (h₀ : f 0 = 0)
    (hs : ∀ k < n, f (k+1) = f k + w k) (k : ℕ) (hk : k ≤ n) :
    f k = subtotal w k := by
  induction k with
  | zero => exact h₀
  | succ k ih => rw [hs k hk, ih (Nat.le_of_succ_le hk), subtotal]

private theorem point_bound {al bl ar br h l r c D : ℤ} (hD : 0 < D)
    (ht : r * (D*2*(4000*S)^3) ≤ c * max 0 (numerator al bl ar br h l)) :
    (r:ℚ)/S ≤ (c:ℚ)/S * max 0
      ((((al:ℚ)/(4000*S) * ((h:ℚ)/(4000*S)) - (bl:ℚ)/(2*(4000*S)^2)) +
        (l:ℚ)/S * ((al:ℚ)/(4000*S) * ((br:ℚ)/(2*(4000*S)^2)) -
          (bl:ℚ)/(2*(4000*S)^2) * ((ar:ℚ)/(4000*S)))) / ((D:ℚ)/S)) := by
  have hs : (0:ℚ) < S := by norm_num [S]
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  have hp : (0:ℚ) < D*2*(4000*S)^3 := by positivity
  have he : (((al:ℚ)/(4000*S) * ((h:ℚ)/(4000*S)) - (bl:ℚ)/(2*(4000*S)^2)) +
      (l:ℚ)/S * ((al:ℚ)/(4000*S) * ((br:ℚ)/(2*(4000*S)^2)) -
        (bl:ℚ)/(2*(4000*S)^2) * ((ar:ℚ)/(4000*S)))) / ((D:ℚ)/S) =
      (numerator al bl ar br h l : ℚ)/(D*2*(4000*S)^3) := by
    unfold numerator
    push_cast
    field_simp
  have hm := max_div_div_right hp.le 0 (numerator al bl ar br h l : ℚ)
  rw [zero_div] at hm
  rw [he,hm,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hs,← mul_div_assoc,le_div_iff₀ hp]
  exact_mod_cast ht

theorem verified {s : DiscountReceipt} {d : DiscountTable} {p : Input} {r : Row}
    (h : s.Bounds d p) (ha : (p.full r).valid) : Discount (p.full r) := by
  obtain ⟨hl,hu,hh,ha₀,hb,hx,hy,hz,hij,hj,hD,hpos,h₁,h₂,h₃,hc⟩ :=
    of_decide_eq_true h.ok
  have next (k : ℕ) (hk : k < d.j) := of_decide_eq_true (h.steps k (Nat.zero_le _) hk)
  have left (k : ℕ) (hk : k < d.i) := (next k (hk.trans_le hij)).2.2.2.2 hk
  have L (k : ℕ) (hk : k ≤ d.j) : s.L k = pairSum p.d.L k :=
    sums (w:=fun x => p.d.L x + p.d.L (x+1)) hl (fun x hx => (next x hx).1) k hk
  have U (k : ℕ) (hk : k ≤ d.j) : s.U k = pairSum p.d.U k :=
    sums (w:=fun x => p.d.U x + p.d.U (x+1)) hu (fun x hx => (next x hx).2.1) k hk
  have X := sums (w:=d.upper) hx (fun k hk => (left k hk).2.2.2) d.i (le_refl _)
  have Y := sums (w:=d.lower) hy (fun k hk => (next k hk).2.2.1) d.j (le_refl _)
  have Z := sums (w:=d.mass) hz (fun k hk => (next k hk).2.2.2.1) d.j (le_refl _)
  refine DiscountTable.verified (d:=d) ⟨?_,?_,?_,?_,?_⟩ ?_ ha
  · rw [zAt,U d.j (le_refl _),U 0 (Nat.zero_le _)] at hpos
    rw [X] at h₁
    rw [Y] at h₂
    rw [Z] at h₃
    exact decide_eq_true ⟨hij,hj,hpos,h₁,h₂,h₃,hc⟩
  · intro k hk hki
    have h' := of_decide_eq_true (h.upper k hk hki)
    rw [zAt,U d.i hij,U k (hki.le.trans hij)] at h'
    exact decide_eq_true h'
  · intro k hk hkj
    have h' := of_decide_eq_true (h.lower k hk hkj)
    rw [zAt,L d.j (le_refl _),L (k+1) hkj] at h'
    exact decide_eq_true h'
  · intro k hk hkj
    have h' := of_decide_eq_true (h.mass k hk hkj)
    rw [zAt,U d.j (le_refl _),U k hkj.le] at h'
    exact decide_eq_true h'
  · intro k hk hki
    have h' := of_decide_eq_true (h.weights k hk hki)
    rw [zAt,L d.i hij,L (k+1) (Nat.le_trans hki hij)] at h'
    exact decide_eq_true h'
  · have H := sums (n:=d.i) (w:=d.old) hh (fun k hk => (left k hk).1)
    have A := sums (n:=d.i) (w:=d.w) ha₀ (fun k hk => (left k hk).2.1)
    have B (k : ℕ) (hk : k ≤ d.i) : s.B k = momB d.w d.old k := by
      refine sums (w:=fun x => d.w x * (2*subtotal d.old x + d.old x)) hb ?_ k hk
      intro x hx'
      rw [← H x hx'.le]
      exact (left x hx').2.2.1
    intro k hk hk'
    have he := h.points k hk hk'
    simp only [pointOK,DiscountTable.pointOK,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at he ⊢
    rcases he with he | ⟨hki,he⟩
    · exact Or.inl he
    rw [A k hki.le,A 0 (Nat.zero_le _),B k hki.le,B 0 (Nat.zero_le _),
      A d.i (le_refl _),A (k+1) hki,B d.i (le_refl _),B (k+1) hki,
      H d.i (le_refl _)] at he
    exact Or.inr ⟨hki,point_bound hD he⟩

end DiscountReceipt
end Sharp.Windows.Strip.GridCost
