module

public import ProphetSecretary.Proofs.FO.SharpnessCurve
public import ProphetSecretary.Proofs.IID.LPJackpot
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Extreme
open Quad IID.Finite
variable {g u v : ℝ} {n : ℕ}

/- free-order.tex:1799–1834. In the coordinates u = exp(-r),
the bounded draw is B(U^n), with U uniform. -/
def bounded (g : ℝ) (n : ℕ) := uniform.map (fun x => B g (x^n))

lemma B_cont (hg : g ∈ Ioo (0:ℝ) 1) : Continuous (B g) :=
  continuous_iff_continuousAt.mpr fun x => (B_deriv hg x).continuousAt

lemma bounded_meas (hg : g ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    Measurable (fun x => B g (x^n)) :=
  ((B_cont hg).comp (continuous_id.pow n)).measurable

lemma bounded_support (hg : g ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    ∀ᵐ x ∂bounded g n, x ∈ Icc 0 (B g 1) := by
  rw [bounded, ae_map_iff (p:=fun x => x ∈ Icc 0 (B g 1)) (bounded_meas hg n).aemeasurable measurableSet_Icc]
  filter_upwards [show ∀ᵐ x ∂uniform, x ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with x hx
  exact B_mem hg ⟨pow_nonneg hx.1.le _, pow_le_one₀ hx.1.le hx.2⟩

lemma bounded_offer (hg : g ∈ Ioo (0:ℝ) 1) (n : ℕ) : Offer (bounded g n) := by
  let := PS.Finite.prob_uniform
  have hp : IsProbabilityMeasure (bounded g n) :=
    ⟨by rw [bounded,Measure.map_apply (bounded_meas hg n) MeasurableSet.univ]; simp⟩
  refine ⟨hp,(bounded_support hg n).mono fun _ h => h.1, ?_⟩
  apply (integrable_const (B g 1)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [bounded_support hg n] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2

lemma bounded_tail (hg : g ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hn : 0 < n) :
    tprob (bounded g n) (B g u) = 1 - u^((n:ℝ)⁻¹) := by
  let := PS.Finite.prob_uniform
  let w := u^((n:ℝ)⁻¹)
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨Real.rpow_nonneg hu.1 _,Real.rpow_le_one hu.1 hu.2 (by positivity)⟩
  have hh : uniform.real (Iic w) = w := by
    rw [uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      inf_eq_right.mpr hw.2,Real.volume_real_Ioc,sub_zero,max_eq_left hw.1]
  have he : (bounded g n).real (Iic (B g u)) = w := by
    refine Eq.trans ?_ hh
    rw [bounded,Measure.real_def,Measure.map_apply (bounded_meas hg n) measurableSet_Iic]
    apply measureReal_congr
    filter_upwards [show ∀ᵐ x ∂uniform, x ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
      with x hx
    change B g (x^n) ≤ B g u ↔ x ≤ w
    rw [(B_mono hg).le_iff_le, ← pow_le_pow_iff_left₀ hx.1.le hw.1 hn.ne',
      show w^n = u from Real.rpow_inv_natCast_pow hu.1 hn.ne']
  let := (bounded_offer hg n).1
  rw [tprob, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, he]

lemma bounded_P (hg : g ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hn : 0 < n) (k : ℕ) :
    P (bounded g n) (B g u) k = B g u +
      ∫ s in u..1, (1 - (s^((n:ℝ)⁻¹))^k)*(density g s)^2 := by
  let μ := bounded g n
  let b := B g u
  have hb : b ∈ Icc 0 (B g 1) := B_mem hg hu
  have hμ : Offer μ := bounded_offer hg n
  obtain ⟨hi,he⟩ := prophetTail_spec hμ hb.1 k
  obtain ⟨hi',he'⟩ := flag_spec hb.1
  let f := fun z => prophetTail μ b k z - flag b z
  have hzero (z) (hz : z ∉ Ioc b (B g 1)) : f z = 0 ∨ z = b := by
    by_cases h : z < b
    · exact Or.inl (by simp [f,prophetTail,flag,h])
    rcases (not_lt.mp h).eq_or_lt with rfl | hz'
    · exact Or.inr rfl
    have hu := not_le.mp fun he => hz ⟨hz',he⟩
    have hz0 : ∀ᵐ x ∂μ, x ≤ z := (bounded_support hg n).mono fun _ h => h.2.trans hu.le
    rw [ae_iff] at hz0
    simp only [not_le] at hz0
    change μ (Ioi z) = 0 at hz0
    exact Or.inl (by simp [f,prophetTail,flag,h,tprob,Measure.real_def,hz0])
  have ht : (∫ z in Ioc b (B g 1), f z) = P μ b k - b := by
    rw [← he]
    conv_rhs => rhs; rw [← he']
    rw [← integral_sub hi hi']
    have hone : (∫ z in Ioc b (B g 1), f z) = ∫ z in Ioi 0, (Ioc b (B g 1)).indicator f z := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc b (B g 1) ⊆ Ioi 0 from fun z hz => hb.1.trans_lt hz.1)]
    rw [hone]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), z ≠ b by rw [ae_iff]; simp] with z hz
    by_cases h : z ∈ Ioc b (B g 1)
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      exact ((hzero z h).resolve_right hz).symm
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s:=Ioc u 1) (f':=fun s => (density g s)^2) measurableSet_Ioc
    (fun s _ => (B_deriv hg s).hasDerivWithinAt) ((B_mono hg).monotone.monotoneOn _) f
  rw [(B_cont hg).image_Ioc_of_strictMono (B_mono hg), ht] at hsub
  rw [add_comm, ← sub_eq_iff_eq_add, hsub, intervalIntegral.integral_of_le hu.2]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have h : ¬B g s < b := not_lt.mpr ((B_mono hg) hs.1).le
  simp only [f,prophetTail,flag,ite_eq_right h,sub_zero,smul_eq_mul,μ,
    bounded_tail hg ⟨hu.1.trans hs.1.le,hs.2⟩ hn, sub_sub_cancel]
  ring

lemma bounded_prophet (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) :
    P (bounded g n) 0 n = boundedMaximum g := by
  have he := bounded_P hg (u:=0) (by simp) hn n
  rw [B_zero,zero_add,intervalIntegral.integral_of_le zero_le_one] at he
  rw [he,boundedMaximum,intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
    rw [Real.rpow_inv_natCast_pow hs.1.le hn.ne']

end Sharp.FO.Extreme
