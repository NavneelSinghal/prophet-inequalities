module

public import ProphetSecretary.Proofs.Games.Flow

/-! Change from the relative clock u of a first arrival to the remaining
horizon t = s(1-u) in the Bellman equation. The integrand measures excess
over the running reward for waiting to expiry. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open Game

variable {G : Game} {B s : ℝ} {S : Finset ℕ}

private lemma remaining_range (hs : s ∈ Ioc (0:ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    s*(1-u) ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hs.1.le (sub_nonneg.mpr hu.2),
    (mul_le_of_le_one_right hs.1.le (sub_le_self _ hu.1)).trans hs.2⟩

private lemma first_coordinate (μ : Law) :
    ∀ᵐ z ∂uniform.prod μ, z.1 ∈ Icc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun _ hu => Ioc_subset_Icc_self hu))

theorem integrable_contribution_prod (h : regular G B) (_hS : (S : Set ℕ) ⊆ G.active)
    (hs : s ∈ Ioc (0:ℝ) 1) (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    Integrable (fun z : ℝ × ℝ => ((1-z.1)^S.card * exp (-(G.ν.real univ)*s*z.1)) *
      (max z.2 (continuation G S (s*(1-z.1))) - G.J*(s*(1-z.1)))) (uniform.prod μ) := by
  have hc : ContinuousOn (fun u => continuation G S (s*(1-u))) (Icc (0:ℝ) 1) :=
    (continuous_v_finite h.1 h.2.1 h.2.2.2 (S : Set ℕ)).comp
      (f := fun u => s*(1-u)) (by fun_prop) (fun _ hu => remaining_range hs hu)
  have hv : Integrable (fun u => continuation G S (s*(1-u))) uniform :=
    (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hj : Integrable (fun u => G.J*(s*(1-u))) uniform :=
    ((show ContinuousOn (fun u => G.J*(s*(1-u))) (Icc (0:ℝ) 1) by
      fun_prop).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hw : Continuous (fun u : ℝ => (1-u)^S.card * exp (-(G.ν.real univ)*s*u)) := by fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw.continuousOn
  exact (((hi.comp_snd uniform).sup (hv.comp_fst μ)).sub (hj.comp_fst μ)).bdd_mul
    (hw.comp continuous_fst).aestronglyMeasurable
    ((first_coordinate μ).mono (fun z hz => hC z.1 hz))

/-- The fallback decision of waiting until expiry guarantees the running
reward on the remaining time. No sign hypothesis on the incoming mark
is needed. -/
theorem contribution_prod_nonneg (h : regular G B) (_hS : (S : Set ℕ) ⊆ G.active)
    (hs : s ∈ Ioc (0:ℝ) 1) (μ : Law) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂uniform.prod μ, 0 ≤ ((1-z.1)^S.card * exp (-(G.ν.real univ)*s*z.1)) *
      (max z.2 (continuation G S (s*(1-z.1))) - G.J*(s*(1-z.1))) := by
  filter_upwards [first_coordinate μ] with z hz
  have ht := remaining_range hs hz
  have hw := wait_le_V (bounded_subset h.1 (S : Set ℕ) ht)
  change s*(1-z.1)*G.J + G.bonus ≤ continuation G S (s*(1-z.1)) at hw
  rw [h.2.1,add_zero,mul_comm] at hw
  exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) _) (exp_pos _).le)
    (sub_nonneg.mpr (hw.trans (le_max_right ..)))

private lemma excess_integral (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) (v w : ℝ) :
    (∫ x, max x v - w ∂μ) = gain μ v + μ.real univ * (v-w) := by
  have he : (fun x => max x v - w) = fun x => pos (x-v) + (v-w) := by
    funext x
    rw [pos, ← sub_self v, max_sub_sub_right]
    ring
  have hp : Integrable (fun x => pos (x-v)) μ := (hi.sub (integrable_const v)).pos_part
  rw [he,integral_add hp (integrable_const _),integral_const,smul_eq_mul]
  rfl

private lemma scale_interval (F : ℝ → ℝ) (s : ℝ) :
    (∫ t in (0:ℝ)..s, F t) = s * ∫ u, F (s*(1-u)) ∂uniform := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun t => F (s*t)) 1
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one] at he
  rw [uniform,he,← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]

theorem integral_contribution (_h : regular G B) (_hS : (S : Set ℕ) ⊆ G.active)
    (_hs : s ∈ Ioc (0:ℝ) 1) (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    (∫ t in (0:ℝ)..s, contribution G S μ t) =
      phase G s * s^(S.card+1) * (∫ u, ∫ x,
        ((1-u)^S.card * exp (-(G.ν.real univ)*s*u)) *
          (max x (continuation G S (s*(1-u))) - G.J*(s*(1-u))) ∂μ ∂uniform) := by
  rw [scale_interval, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [integral_const_mul,excess_integral μ hi,contribution,phase,phase,mul_pow,pow_succ]
  rw [show G.ν.real univ * (s*(1-u)) = G.ν.real univ*s + -(G.ν.real univ)*s*u by ring,exp_add]
  ring

end Sharp.PS.Flow
