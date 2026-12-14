module

public import ProphetSecretary.Proofs.Windows.StripWeights
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reconstruction of the linear and step profiles from their ordinates. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.Strip.WeightsMesh
open StripDP

def interp (m : ℕ) (u : ℕ → ℝ) : Fn := fun x =>
  let i := ⌊x*m⌋₊
  line (x*m-i) (u i) (u (i+1))

def step (m : ℕ) (u : ℕ → ℝ) : Fn := fun x =>
  u (min ⌊x*m⌋₊ (m-1))

variable {a : Test}

theorem interp_node (hm : 0 < a.m) (u : ℕ → ℝ) (i : ℕ) :
    interp a.m u (a.t i) = u i := by
  simp [interp,Test.t,div_mul_cancel₀ _ (Nat.cast_pos (α:=ℝ) |>.mpr hm).ne',line]

theorem interp_affine (hm : 0 < a.m) (u : ℕ → ℝ) : Affine a (interp a.m u) := by
  intro i _ z hz
  rcases hz.2.eq_or_lt with rfl | hz'
  · simp [line]
  rw [interp_node hm,interp_node hm]
  have hp : (0:ℝ) < a.m := Nat.cast_pos.mpr hm
  have he : line z (a.t i) (a.t (i+1))*a.m = (i:ℝ)+z := by
    unfold line Test.t
    push_cast
    field_simp
    ring
  have hf : ⌊(i:ℝ)+z⌋₊ = i := by
    refine (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hz.1)).mpr ?_
    exact ⟨le_add_of_nonneg_right hz.1,add_lt_add_right hz' _⟩
  simp only [interp,he,hf,add_sub_cancel_left]

theorem step_constant (hm : 0 < a.m) (u : ℕ → ℝ) : Constant a (step a.m u) u := by
  intro i hi x hx
  have hp : (0:ℝ) < a.m := Nat.cast_pos.mpr hm
  have hl : (i:ℝ) ≤ x*a.m := (div_le_iff₀ hp).mp hx.1
  have hr : x*a.m < ((i+1:ℕ):ℝ) := (lt_div_iff₀ hp).mp hx.2
  rw [Nat.cast_succ] at hr
  have hf := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).mpr ⟨hl,hr⟩
  rw [step,hf,min_eq_left (Nat.le_sub_one_of_lt hi)]

theorem step_last (hm : 0 < a.m) (u : ℕ → ℝ) : step a.m u 1 = u (a.m-1) := by
  rw [← node_end hm,step,Test.t,div_mul_cancel₀ _ (Nat.cast_pos (α:=ℝ) |>.mpr hm).ne',
    Nat.floor_natCast,min_eq_right (Nat.sub_le _ _)]

theorem step_meas (m : ℕ) (u : ℕ → ℝ) : Measurable (step m u) :=
  (measurable_of_countable (fun i : ℕ => u (min i (m-1)))).comp
    (measurable_id'.mul_const (m:ℝ)).nat_floor

end Sharp.Windows.Strip.WeightsMesh
