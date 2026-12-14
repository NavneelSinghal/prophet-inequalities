module

public import ProphetSecretary.Proofs.Fixed.GainTriangle
public import ProphetSecretary.Proofs.Fixed.LossAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration of the two conditional bounds in fix.tex:529–544.
Combining these with the projection in fix.tex:641–655 reduces the
lemma to equation fix:info and monotonicity of the pending price U. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

variable {F : Reduction} {A S : Finset ℕ} {i : ℕ} {H : ℝ}

theorem mass_cont (h : F.base) (hu : MonotoneOn F.plan.U (Icc 0 1)) (hi : i ∈ F.labels) :
    ContinuousOn (mass F i) (Icc 0 1) := by
  have hh := intervalIntegral.continuousOn_primitive_interval'
    (pre_int h hu hi (s := 0) (t := 1) le_rfl le_rfl zero_le_one) right_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hh
  have he : mass F i = fun s => 1-(-(∫ x in (1:ℝ)..s, preTail F i x))-s*F.E.pᵢ i := by
    funext s
    rw [mass,intervalIntegral.integral_symm]
  rw [he]
  exact (continuousOn_const.sub hh.neg).sub (continuousOn_id.mul continuousOn_const)

theorem tilted_cont (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (hi : i ∈ F.labels) : ContinuousOn (fun s => tilted F s i) (Icc 0 1) :=
  (continuousOn_id.mul continuousOn_const).div (mass_cont h hu hi)
    (fun _ hs => (mass_pos h hp hu hi hs).ne')

theorem info_cont (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (left : Bool) : ContinuousOn (info F (finite h).toFinset left) (Icc 0 1) := by
  have hm := fun i hi => mass_cont h hu (i := i) ((finite h).mem_toFinset.mp hi)
  have hc := fun i hi => tilted_cont h hp hu (i := i) ((finite h).mem_toFinset.mp hi)
  unfold info expect weight
  apply ContinuousOn.mul (continuousOn_finsetProd _ hm)
  apply continuousOn_finsetSum
  intro B hB
  apply ContinuousOn.mul
  · apply ContinuousOn.mul
    · exact continuousOn_finsetProd _ fun i hi => hc i (Finset.mem_powerset.mp hB hi)
    · exact continuousOn_finsetProd _ fun i hi =>
        continuousOn_const.sub (hc i (Finset.mem_sdiff.mp hi).1)
  · cases left <;> simp only [payoff, Bool.false_eq_true, ite_false, ite_true, b, pos] <;> fun_prop

theorem edge_cont (F : Reduction) (S : Finset ℕ) (H : ℝ) (left : Bool) :
    Continuous (fun s => F.E.q * expect F.z S (edge F H left s)) := by
  cases left <;> simp only [expect, edge, Bool.false_eq_true, ite_false, ite_true, pos] <;> fun_prop

theorem edge_integral (F : Reduction) (S : Finset ℕ) (H : ℝ) (left : Bool) (x y : ℝ) :
    (∫ s in x..y, F.E.q * expect F.z S (edge F H left s)) =
      F.E.q * expect F.z S (fun A => ∫ s in x..y, edge F H left s A) := by
  unfold expect
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun A s => weight F.z S A * edge F H left s A)
      (fun A _ => Continuous.intervalIntegrable (by
        cases left <;> simp only [edge, Bool.false_eq_true, ite_false, ite_true, pos] <;>
          fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]

theorem triangle_bound (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hb : F.d < F.E.B F.labels 1)
    (hinfo : Information F (finite h).toFinset) :
    F.E.q / (2*F.Lavg H) * expect F.z (finite h).toFinset
      (fun A => (b F F.a A-F.d)^2) ≤ F.gain := by
  let S := (finite h).toFinset
  have ha := a_mem h
  have h₀ := intervalIntegral.integral_mono_on (μ := volume) (g := info F S true) ha.1.le
    ((edge_cont F S H true).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ha.1.le]
      exact (info_cont h hp hu true).mono (Icc_subset_Icc le_rfl ha.2.le)))
    (fun _ hs => point_left h hp hu he hs)
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) (g := info F S false) ha.2.le
    ((edge_cont F S H false).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ha.2.le]
      exact (info_cont h hp hu false).mono (Icc_subset_Icc ha.1.le le_rfl)))
    (fun _ hs => point_right h hp hu he hs)
  rw [edge_integral] at h₀ h₁
  refine le_trans ?_ ((add_le_add h₀ h₁).trans hinfo)
  rw [← mul_add, ← expect_add]
  have hh := expect_mono (z_all h hp hu) (fun A hA =>
    areas h (show ↑A ⊆ F.labels from fun _ hi => (finite h).mem_toFinset.mp (hA hi)) he hb)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (q_pos h).le)
  unfold expect
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Lemma fix:variance after the calculation of the gain integrand
in fix.tex:395–442 and monotonicity of U in fix.tex:443–445. -/
theorem of_information (F : Reduction) (h : F.base) (hp : F.standard)
    (hb : F.d < F.E.B F.labels 1) (H : ℝ) (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H)
    (hinfo : Information F (finite h).toFinset)
    (hstream : ∀ ν, F.referenceLaw ν → MonotoneOn F.plan.U (Icc 0 1)) :
    0 < F.Lavg H ∧
    F.E.q / (2*F.Lavg H) * (∑' i : F.labels, F.z i * (1-F.z i) * F.Δ i ^ 2) ≤ F.gain ∧
    ∀ i ∈ F.labels, F.E.odds i * (F.e i + F.a/2) ≤ F.Δ i := by
  have hu : MonotoneOn F.plan.U (Icc 0 1) := by
    rcases hp with hl | ⟨ν,hν⟩
    · exact (affine_shape h hl).mono
    · exact hstream ν hν
  exact of_triangle_bound F h hp H he (triangle_bound h hp hu he hb hinfo)

end Sharp.Fixed.Gain
