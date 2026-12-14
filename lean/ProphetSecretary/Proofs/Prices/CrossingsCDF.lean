module

public import ProphetSecretary.Proofs.Prices.CrossingsData
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Monotone

/-! Averaging over the clocks first gives a finite sum of primitive
integrals up to the crossing times. This is the Tonelli step in the
proof of ran:density, in the opposite order of integration. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open Game PS Flow Movement
variable {G : Game} {A S T : Finset ℕ} {x y s t q : ℝ}

theorem weight_cont (A S : Finset ℕ) : Continuous (weight A S) := by
  unfold weight
  fun_prop

theorem pending_cut (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) (x : ℝ) :
    ∀ᵐ t ∂uniform, G.v S t ≤ x ↔ t ≤ cut G S x := by
  have hn : ∀ᵐ t ∂uniform, t ≠ cut G S x := by
    refine ae_restrict_of_ae ?_
    simp [ae_iff]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)),hn]
    with t ht ht'
  constructor
  · intro hx
    by_contra! hlt
    obtain ⟨r, hr,hr'⟩ := exists_between hlt
    have hu : r ∈ Icc (0:ℝ) 1 := ⟨(facts h hS x).1.1.trans hr.le,hr'.le.trans ht.2⟩
    exact hr.not_ge (((facts h hS x).2 r hu).1
      ((v_strict h hS hu (Ioc_subset_Icc_self ht) hr').trans_le hx))
  · intro he
    exact le_of_not_gt fun hg => (lt_of_le_of_ne he ht').not_ge
      (((facts h hS x).2 t (Ioc_subset_Icc_self ht)).2 hg.le)

private def path (G : Game) (q x : ℝ) (w : Sample) (t : ℝ) : ℝ :=
  q / probLeft G t w * ind (price G (max 0 (min 1 t)) w ≤ x)

private theorem path_int (h : Setup G) (hA : (A : Set ℕ) = G.active) (q x : ℝ) :
    Integrable (Function.uncurry (path G q x)) (G.sample.prod uniform) := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  have := sample_prob hB
  have hν : positiveMarks G.ν B := by rw [h.zero]; simp [positiveMarks]
  have hm : Measurable (Function.uncurry (path G q x)) :=
    (measurable_const.div (Approx.measurable_probLeft hB)).mul (Measurable.ite
      (measurableSet_le (Approx.measurable_price hB h.unit.1.2.1) measurable_const)
      measurable_const measurable_const)
  have hsub : (A : Set ℕ) ⊆ G.active := hA.subset
  have hp := Q_pos h hsub
  refine (integrable_const (|q| / Q G A)).mono' hm.aestronglyMeasurable ?_
  have ht : ∀ᵐ z ∂G.sample.prod uniform, z.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  have hh := (Approx.probLeft_mem hB hν (Ioc_subset_Icc_self hz) z.1).1
  rw [← Approx.fail_full hB hν,← hA,fail_eq h hsub] at hh
  simp only [Function.uncurry,path,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_pos (hp.trans_le hh),ind]
  split
  · rw [abs_one,mul_one]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp hh
  · rw [abs_zero,mul_zero]
    positivity

private theorem average_eq (h : Setup G) (hA : (A : Set ℕ) = G.active) (q x : ℝ) :
    ∀ᵐ t ∂uniform, (∫ w, path G q x w t ∂G.sample) =
      ∑ S ∈ A.powerset, (Ioc 0 (cut G S x)).indicator (fun u => weight A S u * (q / Q G S)) t := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  have hsub {S : Finset ℕ} (hS : S ∈ A.powerset) : (S : Set ℕ) ⊆ G.active :=
    hA ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
  have ht : ∀ᵐ t ∂uniform, ∀ S ∈ A.powerset, G.v S t ≤ x ↔ t ≤ cut G S x :=
    A.powerset.eventually_all.mpr fun _ hS => pending_cut h (hsub hS) x
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)),ht]
    with t ht' ht
  simp only [path, min_eq_right ht'.2,max_eq_right ht'.1.le,price,probLeft,Game.pending,← hA]
  rw [Percentile.pending_average hB A ht' (fun U => q / fail G U t * ind (G.v U t ≤ x))]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [fail_eq h (hsub hS)]
  by_cases hx : G.v S t ≤ x <;> simp [ind,indicator,hx,ht'.1,← ht S hS]


theorem cdf_eq (h : Setup G) (hA : (A : Set ℕ) = G.active) (q x : ℝ) :
    xiCDF G q x = ∑ S ∈ A.powerset, ∫ t in (0:ℝ)..cut G S x, weight A S t * (q / Q G S) := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  have := sample_prob hB
  have hsub {S : Finset ℕ} (hS : S ∈ A.powerset) : (S : Set ℕ) ⊆ G.active :=
    hA ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
  calc
    _ = ∫ w, ∫ t, path G q x w t ∂uniform ∂G.sample := by
      unfold xiCDF xi
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [intervalIntegral.integral_of_le zero_le_one]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [path,min_eq_right ht.2,max_eq_right ht.1.le]
    _ = _ := by
      rw [integral_integral_swap (path_int h hA q x),integral_congr_ae (average_eq h hA q x)]
      have hi (S : Finset ℕ) (_h : S ∈ A.powerset) :
          Integrable ((Ioc 0 (cut G S x)).indicator (fun u => weight A S u * (q / Q G S))) uniform :=
        (((weight_cont A S).mul continuous_const).integrableOn_Icc.mono_set
          (Ioc_subset_Icc_self (a := 0) (b := 1))).indicator measurableSet_Ioc
      rw [integral_finsetSum _ hi]
      refine Finset.sum_congr rfl fun S hS => ?_
      have ht := (facts h (hsub hS) x).1
      rw [uniform,setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc le_rfl ht.2),intervalIntegral.integral_of_le ht.1]

def Regular (G : Game) (x : ℝ) :=
  ∀ S : Finset ℕ, (S : Set ℕ) ⊆ G.active → DifferentiableAt ℝ (cut G S) x

theorem regular_ae (h : Setup G) : ∀ᵐ x ∂volume, Regular G x :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hS => (mono h hS).ae_differentiableAt

theorem cdf_deriv (h : Setup G) (hA : (A : Set ℕ) = G.active) (q : ℝ) (hr : Regular G x) :
    deriv (xiCDF G q) x = ∑ S ∈ A.powerset,
      weight A S (cut G S x) * (q / Q G S) * deriv (cut G S) x := by
  rw [show xiCDF G q = _ from funext (cdf_eq h hA q)]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro S hS
  have hc : Continuous (fun t => weight A S t * (q / Q G S)) :=
    (weight_cont A S).mul continuous_const
  have hs : (S : Set ℕ) ⊆ G.active := hA ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).comp x (hr S hs).hasDerivAt

end Sharp.Prices.Crossings
