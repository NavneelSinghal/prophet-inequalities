module

public import ProphetSecretary.Companion
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact coefficients of critical_policy.json, in ascending degree.
The polynomial and its derivative use the two Horner recursions in anchor.py. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle

def δ : ℝ := 0.086853194394216737
def τ : ℝ := 0.040255414859911021

def shapeCoeffs : List ℝ :=
  [0.053302213869335827,
   -0.000009994709330567861,
   0.000064824151979805465,
   0.0000032325519286954419,
   0.0000002479146480528759,
   0.000000017693642101018596,
   0.000000001314362819344151,
   0.0000000001008844259671639]

def shapeVal : List ℝ → ℝ → ℝ
  | [] => fun _ => 0
  | c::cs => fun z => c + shapeVal cs z * z

def shapeSlope : List ℝ → ℝ → ℝ
  | [] => fun _ => 0
  | _::cs => fun z => shapeSlope cs z * z + shapeVal cs z

def ψ := shapeVal shapeCoeffs
def ψ' := shapeSlope shapeCoeffs
def σ (r : ℝ) := τ * (r + r*(1-r)*ψ (2*r-1))
def σ' (r : ℝ) := τ * (1 + (1-2*r)*ψ (2*r-1) + 2*(r*(1-r))*ψ' (2*r-1))

theorem δ_pos : 0 < δ := by norm_num [δ]
theorem τ_pos : 0 < τ := by norm_num [τ]

@[simp] theorem σ_zero : σ 0 = 0 := by simp [σ]
@[simp] theorem σ_one : σ 1 = τ := by simp [σ]

private theorem shape_deriv (cs : List ℝ) (z : ℝ) :
    HasDerivAt (shapeVal cs) (shapeSlope cs z) z := by
  induction cs with
  | nil => exact hasDerivAt_const _ _
  | cons c cs ih =>
    rw [shapeVal,shapeSlope]
    have he := (ih.mul (hasDerivAt_id' z)).const_add c
    rw [mul_one] at he
    exact he

theorem ψ_deriv (z : ℝ) : HasDerivAt ψ (ψ' z) z := shape_deriv _ _

theorem σ_deriv (r : ℝ) : HasDerivAt σ (σ' r) r := by
  have d := hasDerivAt_id' r
  have dz := (d.const_mul 2).sub_const 1
  have dp := (ψ_deriv (2*r-1)).comp r dz
  have hd := (d.add ((d.mul (d.const_sub 1)).mul dp)).const_mul τ
  convert hd using 1
  · rfl
  simp only [σ',Function.comp_apply,Pi.mul_apply]
  ring

private theorem shape_bounds (cs : List ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    |shapeVal cs z| ≤ shapeVal (cs.map abs) 1 ∧
    |shapeSlope cs z| ≤ shapeSlope (cs.map abs) 1 := by
  induction cs with
  | nil => simp [shapeVal,shapeSlope]
  | cons c cs ih =>
    have hmul (x : ℝ) : |x * z| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hz
    simp only [List.map_cons,shapeVal,shapeSlope,mul_one]
    exact ⟨(abs_add_le _ _).trans (add_le_add le_rfl ((hmul _).trans ih.1)),
      (abs_add_le _ _).trans (add_le_add ((hmul _).trans ih.2) ih.1)⟩

private theorem shape_norm :
    shapeVal (shapeCoeffs.map abs) 1 + (1/2) * shapeSlope (shapeCoeffs.map abs) 1 < 0.1 := by
  norm_num [shapeCoeffs,shapeVal,shapeSlope]

theorem σ'_bounds {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    0 < σ' r ∧ σ' r ≤ 1.1 * τ := by
  have hz : |2*r-1| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hw : |2*(r*(1-r))| ≤ 1/2 := by
    rw [abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)))]
    linarith [sq_nonneg (2*r-1)]
  have he : |(1-2*r)*ψ (2*r-1) + 2*(r*(1-r))*ψ' (2*r-1)| < 0.1 := by
    have hu := shape_bounds shapeCoeffs hz
    apply lt_of_le_of_lt (abs_add_le _ _) (lt_of_le_of_lt _ shape_norm)
    rw [abs_mul,abs_mul,abs_sub_comm 1]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hz).trans hu.1)
      (mul_le_mul hw hu.2 (abs_nonneg _) (by norm_num))
  obtain ⟨ha,hb⟩ := abs_lt.mp he
  rw [σ',mul_comm 1.1]
  exact ⟨mul_pos τ_pos (by linarith only [ha]),
    mul_le_mul_of_nonneg_left (by linarith only [hb]) τ_pos.le⟩

theorem σ_mono : StrictMonoOn σ (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r _ => (σ_deriv r).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [(σ_deriv r).deriv]
  exact (σ'_bounds (interior_subset hr)).1

end Sharp.IID.Middle
