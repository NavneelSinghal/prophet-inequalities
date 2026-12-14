module

public import ProphetSecretary.Proofs.Windows.StripRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two primitives in Charge.finish. The upper endpoint for
the difference depends on the sign of the affine coefficient. -/
@[expose] public section
open Real Set MeasureTheory
namespace Sharp.Windows.Strip.FeeCost
open LogCost WeightsMesh StripChord StripDP

def X (i : ℕ) : ℚ := i/22
def first (i : ℕ) (l : ℤ) : ℚ := (1 + l/10^9)*X i
def second (i : ℕ) (l : ℤ) : ℚ := (1 + 2*l/10^9)*(X i)^2/4

def top (f : ℕ → ℤ → ℚ) (L : ℕ → ℤ) (i : ℕ) (v : ℚ) :=
  if 0 ≤ v then v*(f (i+1) (L (i+1)+120)-f i (L i))
  else v*(f (i+1) (L (i+1))-f i (L i+120))

def ordinate (p : Input) (i : ℕ) : ℚ := (p.charge i:ℚ)/S

def value (p : Input) (L : ℕ → ℤ) (i : ℕ) :=
  let v := ordinate p i
  let d := ordinate p (i+1)-v
  top first L i (v-i*d) + top second L i (22*d)

def check (p : Input) (L : ℕ → ℤ) (fee : ℤ) :=
  decide ((∑ i ∈ Finset.range 22, value p L i) ≤ (fee:ℚ)/S)

variable {L : ℕ → ℤ} {p : Input} {r : Row} {i : ℕ} {fee : ℤ}

def Logs (L : ℕ → ℤ) := ∀ i ≤ 22,
  log (x i) ∈ Icc (-((L i:ℝ)+120)/10^9) (-(L i:ℝ)/10^9)

private theorem a_bounds (h : Logs L) (hi : i ≤ 22) :
    a (x i) ∈ Icc (first i (L i):ℝ) (first i (L i+120):ℝ) := by
  have hh := h i hi
  have pos : 0 ≤ x i := by unfold x; positivity
  have he : (X i:ℝ) = x i := by norm_num [X,x]
  unfold first a
  push_cast
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hh.2]) pos,
    mul_le_mul_of_nonneg_right (by linarith only [hh.1]) pos⟩

private theorem b_bounds (h : Logs L) (hi : i ≤ 22) :
    b (x i) ∈ Icc (second i (L i):ℝ) (second i (L i+120):ℝ) := by
  have hh := h i hi
  have he : (X i:ℝ) = x i := by norm_num [X,x]
  unfold second b
  push_cast
  rw [he]
  constructor <;> apply div_le_div_of_nonneg_right _ (by norm_num) <;>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _) <;> linarith only [hh.1,hh.2]

private theorem upper {f : ℕ → ℤ → ℚ} {u v : ℝ} (m : ℚ)
    (hu : u ∈ Icc (f i (L i):ℝ) (f i (L i+120):ℝ))
    (hv : v ∈ Icc (f (i+1) (L (i+1)):ℝ) (f (i+1) (L (i+1)+120):ℝ)) :
    (m:ℝ)*(v-u) ≤ (top f L i m:ℝ) := by
  unfold top
  split <;> rename_i hm <;> push_cast
  · exact mul_le_mul_of_nonneg_left (sub_le_sub hv.2 hu.1) (by exact_mod_cast hm)
  · exact mul_le_mul_of_nonpos_left (sub_le_sub hv.1 hu.2)
      (by exact_mod_cast le_of_not_ge hm)

theorem term (p : Input) (r : Row) (h : Logs L) (hi : i < 22) :
    chargeStart (p.test r) i * (a (x (i+1))-a (x i)) +
      chargeSlope (p.test r) i * (b (x (i+1))-b (x i)) ≤ (value p L i:ℝ) := by
  let d := ordinate p (i+1)-ordinate p i
  have he (k : ℕ) : (p.test r).p.ℓ (x k) = (ordinate p k:ℝ) := by
    have hk : (chargeGrid (p.test r)).t k = x k := by norm_num [Test.t,chargeGrid,x]
    rw [← hk,p.ell]
    simp [scaled,ordinate]
  have hs : chargeSlope (p.test r) i = ((22*d:ℚ):ℝ) := by
    unfold chargeSlope d
    rw [he,he]; push_cast; rfl
  have ht : chargeStart (p.test r) i = ((ordinate p i-i*d:ℚ):ℝ) := by
    rw [chargeStart,hs,he]
    unfold x
    push_cast
    ring
  rw [ht,hs,value,Rat.cast_add]
  exact add_le_add (upper _ (a_bounds h hi.le) (a_bounds h hi))
    (upper _ (b_bounds h hi.le) (b_bounds h hi))

theorem sound (r : Row) (h : Logs L) (hc : check p L fee = true) :
    (∫ y in (0:ℝ)..1, -log y*(p.full r).p.ℓ y) ≤ (fee:ℝ)/S := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true hc)
  push_cast at hh
  refine (charge_eq (p.shape r)).trans_le ?_
  exact (Finset.sum_le_sum (fun i hi => term p r h (Finset.mem_range.mp hi))).trans hh

end Sharp.Windows.Strip.FeeCost
