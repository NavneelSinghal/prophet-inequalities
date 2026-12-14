module

public import ProphetSecretary.Proofs.Prices.EarlyData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open PS PS.Flow

variable {G : Game} {f : ℝ → ℝ → ℝ} {μ : Law} {S A : State} {B s : ℝ}

namespace Count

/-- Clamp time in the auxiliary primitive to get a derivative at zero.
On the unit interval this does not change any observation. -/
private def flux (μ : Law) (f : ℝ → ℝ → ℝ) (s : ℝ) :=
  s * ∫ y, f (max 0 (min 1 s)) y ∂μ

private def total (μ : Law) (f : ℝ → ℝ → ℝ) (s : ℝ) := ∫ u in (0:ℝ)..s, flux μ f u

private lemma total_eq (μ : Law) (f : ℝ → ℝ → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    total μ f s = ∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂μ := by
  rw [total,intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [flux,min_eq_right (hu.2.trans hs.2),max_eq_right hu.1.le]

variable [IsFiniteMeasure μ]

private theorem total_deriv (hf : Smooth f) (hn : ∀ᵐ y ∂μ, 0 ≤ y) (s : ℝ) :
    HasDerivAt (total μ f) (flux μ f s) s := by
  obtain ⟨K,hK⟩ := hf.bdd
  have hc : Continuous (flux μ f) := by
    refine continuous_id'.mul (continuous_of_dominated (bound := fun _ => K)
      (fun t => (hf.cont.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable)
      ?_ (integrable_const _) ?_)
    · intro t
      have ht : max 0 (min 1 t) ∈ Icc (0:ℝ) 1 :=
        ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
      filter_upwards [hn] with y hy
      rw [Real.norm_of_nonneg (hf.nn _ ht y hy)]
      exact hK _ ht y hy
    · exact .of_forall fun y => hf.cont.comp (show Continuous
        (fun s : ℝ => (max 0 (min 1 s),y)) by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_cont (hf : Smooth f) (hn : ∀ᵐ y ∂μ, 0 ≤ y) :
    ContinuousOn (fun s => ∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂μ) (Icc 0 1) :=
  (continuous_iff_continuousAt.mpr (fun s => (total_deriv hf hn s).continuousAt)).continuousOn.congr
    (fun _ hs => (total_eq μ f hs).symm)

theorem ratio_cont (hf : Smooth f) (hn : ∀ᵐ y ∂μ, 0 ≤ y) :
    ContinuousOn (fun s => (∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂μ) / s) (Icc 0 1) := by
  have ha : Continuous (fun s => total μ f s / s) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hz : s = 0
    · subst s
      rw [continuousAt_iff_punctured_nhds]
      have h := (total_deriv hf hn 0).tendsto_slope_zero
      have h0 : total μ f 0 = 0 := by simp [total]
      simpa only [zero_add,h0,sub_zero,flux,zero_mul,mul_zero,smul_eq_mul,div_eq_inv_mul]
        using h
    · exact (total_deriv hf hn s).continuousAt.div (continuousAt_id' s) hz
  exact ha.continuousOn.congr (fun _ hs => congrArg (· / _) (total_eq μ f hs).symm)

theorem primitive_deriv (hf : Smooth f) (hn : ∀ᵐ y ∂μ, 0 ≤ y) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂μ)
      (s * ∫ y, f s y ∂μ) s := by
  have h := total_deriv hf hn s
  rw [flux,min_eq_right hs.2.le,max_eq_right hs.1.le] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  exact (total_eq μ f ht).symm

end Count

theorem count_zero (G : Game) (f : ℝ → ℝ → ℝ) (S : State) : count G f S 0 = 0 := by
  simp [count]

theorem count_nonneg (hg : regular G B) (hf : Smooth f) (hS : ↑S ⊆ G.active)
    (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ count G f S s := by
  have h {μ : Law} (hn : ∀ᵐ y ∂μ, 0 ≤ y) : 0 ≤ ∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂μ :=
    intervalIntegral.integral_nonneg hs.1 (fun u hu => mul_nonneg hu.1
      (integral_nonneg_of_ae (hn.mono fun y hy => hf.nn u ⟨hu.1,hu.2.trans hs.2⟩ y hy)))
  exact add_nonneg (h (hg.1.2.2.2.1.mono fun _ hy => hy.1))
    (Finset.sum_nonneg fun i hi => div_nonneg (h (hg.1.2.2.1 _ (hS hi)).1.2.1) hs.1)

theorem count_cont (hg : regular G B) (hf : Smooth f) (hS : ↑S ⊆ G.active) :
    ContinuousOn (count G f S) (Icc 0 1) := by
  have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
  unfold count
  refine (Count.primitive_cont hf (hg.1.2.2.2.1.mono fun _ hy => hy.1)).add ?_
  apply continuousOn_finsetSum
  intro i hi
  have ho := (hg.1.2.2.1 i (hS hi)).1
  have := ho.1
  exact Count.ratio_cont hf ho.2.1

theorem count_deriv (hg : regular G B) (hf : Smooth f) (hS : ↑S ⊆ G.active)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (count G f S)
      (s*(∫ y, f s y ∂G.ν) + ∑ i ∈ S, ((∫ y, f s y ∂G.law i) -
        (count G f S s - count G f (S.erase i) s)/s)) s := by
  have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
  refine (Count.primitive_deriv hf (hg.1.2.2.2.1.mono fun _ hy => hy.1) hs).add
    (HasDerivAt.fun_sum (A := fun i r => (∫ u in (0:ℝ)..r, u * ∫ y, f u y ∂G.law i) / r) ?_)
  intro i hi
  have ho := (hg.1.2.2.1 i (hS hi)).1
  have := ho.1
  have he : count G f S s - count G f (S.erase i) s =
      (∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂G.law i) / s := by
    unfold count
    rw [← Finset.add_sum_erase _ _ hi]
    ring
  rw [he]
  convert (Count.primitive_deriv hf ho.2.1 hs).div (hasDerivAt_id' s) hs.1.ne' using 1
  field_simp [hs.1.ne']

namespace Count

theorem finite_intensity (hA : ↑A = (G.without 1).active) :
    (G.without 1).intensity = G.ν + ∑ i ∈ A, (G.law i).restrict (Ioi 0) := by
  ext T hT
  rw [Game.intensity,add_apply,add_apply,Measure.sum_apply _ hT,sum_apply]
  congr 1
  rw [tsum_eq_sum (s := A)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have ha : i ∈ (G.without 1).active := hA ▸ (show i ∈ (A : Set ℕ) from hi)
    rw [ite_eq_left ha]
    rfl
  · intro i hi
    have ha : i ∉ (G.without 1).active := by simpa [← hA]
    rw [ite_eq_right ha]
    rfl

theorem swap [IsFiniteMeasure μ] (hf : Smooth f) (hn : ∀ᵐ y ∂μ, 0 ≤ y) :
    Integrable (fun y => ∫ s in (0:ℝ)..1, s * f s y) μ ∧
    (∫ u in (0:ℝ)..1, u * ∫ y, f u y ∂μ) =
      ∫ y, (∫ s in (0:ℝ)..1, s * f s y) ∂μ := by
  obtain ⟨K,hK⟩ := hf.bdd
  let F (t y : ℝ) := t * f t y
  have hm : Continuous (Function.uncurry F) := continuous_fst.mul hf.cont
  have hi : Integrable (Function.uncurry F) (uniform.prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable K ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hn,
      Measure.quasiMeasurePreserving_fst.ae
        (show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc)]
      with z hy ht
    have ht' := Ioc_subset_Icc_self ht
    have hx := hf.nn z.1 ht' z.2 hy
    change ‖z.1 * f z.1 z.2‖ ≤ K
    rw [Real.norm_of_nonneg (mul_nonneg ht'.1 hx)]
    exact (mul_le_of_le_one_left hx ht'.2).trans (hK _ ht' _ hy)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine ⟨hi.integral_prod_right,?_⟩
  simp_rw [← integral_const_mul]
  exact integral_integral_swap hi

end Count

theorem count_eq (hg : regular G B) (hf : Smooth f) (hA : ↑A = (G.without 1).active) :
    count G f A 1 = cost G f := by
  have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
  have hv := Count.swap hf (hg.1.2.2.2.1.mono fun _ hy => hy.1)
  have ho (i : ℕ) (hi : i ∈ A) : Offer (G.law i) := by
    have ha : i ∈ (G.without 1).active := hA ▸ (show i ∈ (A : Set ℕ) from hi)
    exact (hg.1.2.2.1 i ha.1).1
  have hi (i : ℕ) (hi' : i ∈ A) :
      Integrable (fun y => ∫ s in (0:ℝ)..1, s * f s y) ((G.law i).restrict (Ioi 0)) := by
    have := (ho i hi').1
    exact (Count.swap hf (ho i hi').2.1).1.restrict
  rw [count,cost,Count.finite_intensity hA,
    integral_add_measure hv.1 (integrable_finsetSum_measure.mpr hi), integral_finsetSum_measure hi,
    hv.2]
  congr 1
  refine Finset.sum_congr rfl fun i hi' => ?_
  have := (ho i hi').1
  rw [div_one,(Count.swap hf (ho i hi').2.1).2]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(ho i hi').2.1] with y hy hy'
  have hy0 : y = 0 := le_antisymm (not_lt.mp hy') hy
  subst y
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [hf.zero _ (Ioc_subset_Icc_self ht),mul_zero]
  rfl

end Sharp.Prices.Early
