module

public import ProphetSecretary.Proofs.IID.FinitePoissonDensity
import Mathlib.Tactic.Ring

/-! A finite observer can use the same initial rank interval as the
Poisson threshold. Accepting precisely on that interval cannot improve
on the optimal single-draw decision with continuation value z. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal
namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite
open scoped Ranked
variable {n : ℕ} {d : ℝ} {μ : Law} {I : Ranked} {y : ℝ → ℝ}


private theorem poisson_reward {b c : ℝ} (hb : b ∈ Icc 0 I.rate)
    (he : I.x ⁻¹' Ioi c =ᵐ[I.ranks] Ioo 0 b) :
    (∫ v, pos (I.x v - c) ∂I.ranks) + b*c = ∫ v in Ioo 0 b, I.x v ∂I.ranks := by
  have h : (fun v => pos (I.x v - c)) =ᵐ[I.ranks]
      (Ioo 0 b).indicator (fun v => I.x v - c) := by
    filter_upwards [he] with v hv
    have hh : c < I.x v ↔ v ∈ Ioo (0:ℝ) b := hv
    by_cases hlt : c < I.x v
    · exact (max_eq_left (sub_nonneg.mpr hlt.le)).trans
        (indicator_of_mem (hh.mp hlt) (fun v => I.x v - c)).symm
    · exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt hlt))).trans
        (indicator_of_notMem (mt hh.mpr hlt) _).symm
  have hi : Integrable I.x I.ranks := I.finite
  rw [integral_congr_ae h,integral_indicator measurableSet_Ioo,
    integral_sub hi.integrableOn (integrable_const c),I.restrict_ranks hb.2,
    setIntegral_const,Real.volume_real_Ioo_of_le hb.1,sub_zero,smul_eq_mul,sub_add_cancel]

private theorem cutoff_bound {ρ : Law} [IsFiniteMeasure ρ] (hμ : Offer μ)
    (hy : Measurable y) (hl : ρ.map y = μ.restrict (Ioi d)) (A : Set ℝ) (z : ℝ) :
    (∫ v in A, y v ∂ρ) - ρ.real A*z ≤ step μ z - z := by
  have := hμ.1
  have hi : Integrable y ρ := by
    have hr : Integrable id (ρ.map y) := hl.symm ▸ hμ.2.2.integrableOn
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hy.aemeasurable).mp hr
  let g (x : ℝ) := max x z - z
  have hg : Measurable g := (measurable_id.max measurable_const).sub measurable_const
  have hn (x : ℝ) : 0 ≤ g x := sub_nonneg.mpr (le_max_right _ _)
  have hgμ : Integrable g μ := (step_integrable hμ z).sub (integrable_const z)
  have hgρ : Integrable (fun v => g (y v)) ρ :=
    (hi.sup (integrable_const z)).sub (integrable_const z)
  calc
    _ = ∫ v in A, y v - z ∂ρ := by
      rw [integral_sub hi.integrableOn (integrable_const z),setIntegral_const,smul_eq_mul]
    _ ≤ ∫ v in A, g (y v) ∂ρ := integral_mono
      (hi.integrableOn.sub (integrable_const z)) hgρ.integrableOn
      (fun v => sub_le_sub (le_max_left (y v) z) le_rfl)
    _ ≤ ∫ v, g (y v) ∂ρ := setIntegral_le_integral hgρ (.of_forall fun v => hn _)
    _ = ∫ x in Ioi d, g x ∂μ := by rw [← hl,integral_map hy.aemeasurable hg.aestronglyMeasurable]
    _ ≤ ∫ x, g x ∂μ := setIntegral_le_integral hgμ (.of_forall hn)
    _ = _ := by
      unfold g
      rw [integral_sub (step_integrable hμ z) (integrable_const z),integral_const,
        probReal_univ,one_smul,step]

private theorem transform_reward (hT : Transform n d μ I y)
    (hm : Measurable (density n)) (hp : ∀ v, 0 ≤ density n v) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (∫ v in A, I.x v ∂I.ranks) =
      (n:ℝ) * (∫ v in A, y v ∂I.weighted (density n)) := by
  rw [← integral_indicator hA,← integral_indicator hA,I.weighted_integral hm hp,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hT.ord] with v hv
  by_cases ha : v ∈ A
  · simp [ha,hv,mul_assoc]
  · simp [ha]

theorem one_step (hn : 2 ≤ n) (_hd : 0 ≤ d) (hμ : Offer μ)
    (hT : Transform n d μ I y) : OneStep n μ I := by
  intro c
  obtain ⟨b,hb,he⟩ := I.rank_interval c
  refine ⟨b,hb,fun z _ => ?_⟩
  have hp (v : ℝ) : 0 ≤ density n v := (density_pos hn v).le
  have hm := (density_continuous n).measurable
  have hi : Integrable (density n) I.ranks :=
    (density_continuous n).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have : IsFiniteMeasure (I.weighted (density n)) := by
    constructor
    rw [I.weighted_apply hi hp MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  rw [poisson_reward hb he,transform_reward hT hm hp measurableSet_Ioo]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hc := cutoff_bound hμ hT.meas hT.law (Ioo 0 b) z
  rw [I.weighted_real hi hp measurableSet_Ioo,I.restrict_ranks hb.2,
    density_integral hn hb.1] at hc
  linarith only [hc]

end Sharp.IID.FinitePoisson
