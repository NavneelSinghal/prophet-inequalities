module

public import ProphetSecretary.Proofs.FO.ArrivalSurvival
public import ProphetSecretary.Proofs.FO.Polygon

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}

def profile (X : Family n) (a : Fin n → ℝ) (x : ℝ) :=
  if x = 0 then 1 else T X a (1/x)

lemma profile_at {x : ℝ} (hx : 0 < x) : profile X a x = T X a (1/x) :=
  ite_eq_right hx.ne'

lemma profile_mem (hX : Regular X) (ha : Speeds a) :
    MapsTo (profile X a) (Ici 0) (Icc 0 1) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with rfl|hx
  · simp [profile]
  rw [profile_at hx]
  exact T_mem hX ha (by positivity)

lemma profile_anti (hX : Regular X) (ha : Speeds a) :
    AntitoneOn (profile X a) (Ici 0) := by
  intro x hx y hy h
  rcases (mem_Ici.mp hx).eq_or_lt with rfl|hx
  · simpa only [profile,ite_true] using (profile_mem hX ha hy).2
  have hy' := hx.trans_le h
  have := dT_finite hX ha
  rw [profile_at hx,profile_at hy', ← cum_T hX ha (by positivity), ← cum_T hX ha (by positivity)]
  exact measureReal_mono (Icc_subset_Icc_right (one_div_le_one_div_of_le hx h))

def joint (φ : ℝ → ℝ → ℝ) (x r : ℝ) :=
  (Icc 0 (1/x)).indicator (fun u => u*φ x u) r

lemma joint_meas {φ : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry φ)) :
    Measurable (Function.uncurry (joint φ)) := by
  apply Measurable.ite
  · exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.div measurable_fst))
  · exact measurable_snd.mul hm
  · exact measurable_const

lemma joint_at (φ : ℝ → ℝ → ℝ) {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    joint φ x r = (Iic (1/r)).indicator (fun u => r*φ u r) x := by
  simp only [joint,indicator,mem_Icc,mem_Iic,hr.le,true_and,le_one_div hr hx]

lemma joint_inner (φ : ℝ → ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), joint φ x r) = r*(∫ x in (0:ℝ)..1/r, φ x r) := by
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 1/r), ← integral_const_mul,
    ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hx => joint_at φ hx hr)

lemma joint_int_one (μ : Law) [IsFiniteMeasure μ] (hμ : ∀ᵐ r ∂μ, 0 < r) :
    Integrable (Function.uncurry (joint (fun _ _ => 1))) ((volume.restrict (Ioi 0)).prod μ) := by
  apply (integrable_prod_iff' (joint_meas measurable_const).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hμ] with r hr
    have hh : IntegrableOn (fun _ : ℝ => r*1) (Ioi 0 ∩ Iic (1/r)) volume := by
      rw [Ioi_inter_Iic]
      exact integrable_const _
    rw [inter_comm,← integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet] at hh
    exact hh.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                       exact (joint_at (fun _ _ => 1) hx hr).symm)
  · apply (integrable_const (1:ℝ)).congr
    filter_upwards [hμ] with r hr
    have eq : (fun x => ‖Function.uncurry (joint (fun _ _ => 1)) (x,r)‖) =
        (fun x => joint (fun _ _ => 1) x r) := by
      funext x
      exact norm_of_nonneg (indicator_nonneg (s := Icc 0 (1/x)) (f := fun u => u*1) (fun _ h => mul_nonneg h.1 zero_le_one) r)
    rw [eq,joint_inner _ hr, intervalIntegral.integral_const, smul_eq_mul, sub_zero,mul_one,
      mul_one_div,div_self hr.ne']

lemma joint_int (μ : Law) [IsFiniteMeasure μ] (hμ : ∀ᵐ r ∂μ, 0 < r)
    {φ : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry φ)) {C : ℝ}
    (hb : ∀ᵐ r ∂μ, ∀ x : ℝ, 0 < x → ‖φ x r‖ ≤ C) :
    Integrable (Function.uncurry (joint φ)) ((volume.restrict (Ioi 0)).prod μ) := by
  apply ((joint_int_one μ hμ).mul_const C).mono' (joint_meas hm).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae hb, Measure.quasiMeasurePreserving_snd.ae hμ] with z hx h hr
  simp only [Function.uncurry,joint,indicator]
  split
  · rw [norm_mul, norm_of_nonneg hr.le,mul_one]
    exact mul_le_mul_of_nonneg_left (h _ hx) hr.le
  · simp

/-- Fubini in reciprocal coordinates. The factor r cancels the length
1/r. Keeping the original variable of integration in the second integral
makes the endpoint convention for flat portions of T immaterial. -/
def slice (μ : Law) (φ : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∫ r in Icc (0:ℝ) (1/x), r * φ x r ∂μ

lemma slice_eq (μ : Law) (φ : ℝ → ℝ → ℝ) (x : ℝ) :
    slice μ φ x = ∫ r, joint φ x r ∂μ :=
  (integral_indicator measurableSet_Icc).symm

lemma swap (μ : Law) [IsFiniteMeasure μ] (hμ : ∀ᵐ r ∂μ, 0 < r)
    {φ : ℝ → ℝ → ℝ} (hi : Integrable (Function.uncurry (joint φ))
      ((volume.restrict (Ioi 0)).prod μ)) :
    IntegrableOn (slice μ φ) (Ioi 0) ∧
    Integrable (fun r => r*(∫ x in (0:ℝ)..1/r, φ x r)) μ ∧
    (∫ x in Ioi (0:ℝ), slice μ φ x) = ∫ r, r*(∫ x in (0:ℝ)..1/r, φ x r) ∂μ := by
  have h : (fun r => ∫ x in Ioi (0:ℝ), joint φ x r) =ᵐ[μ]
      (fun r => r*(∫ x in (0:ℝ)..1/r, φ x r)) :=
    hμ.mono (fun _ hr => joint_inner φ hr)
  rw [show slice μ φ = (fun x => ∫ r, joint φ x r ∂μ) from funext (slice_eq μ φ)]
  exact ⟨hi.integral_prod_left, hi.integral_prod_right.congr h,
    (integral_integral_swap hi).trans (integral_congr_ae h)⟩

lemma swap_const (μ : Law) [IsFiniteMeasure μ] (hμ : ∀ᵐ r ∂μ, 0 < r) (b : ℝ) :
    IntegrableOn (fun x => ∫ r in Icc (0:ℝ) (1/x), b*r ∂μ) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), ∫ r in Icc (0:ℝ) (1/x), b*r ∂μ) = μ.real univ * b := by
  have i := joint_int μ hμ (φ := fun _ _ => b) measurable_const (C := ‖b‖)
    (Eventually.of_forall (fun _ _ _ => le_rfl))
  obtain ⟨hi,-,e⟩ := swap μ hμ i
  unfold slice at hi e
  simp only [mul_comm _ b] at hi e
  refine ⟨hi,e.trans ?_⟩
  rw [← smul_eq_mul, ← setIntegral_const, setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [hμ] with r hr
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  field_simp

lemma drop_pos (hX : Regular X) (ha : Speeds a) (i : Fin n) : ∀ᵐ r ∂dropLaw X a i, 0 < r := by
  have := drop_noAtoms hX ha i
  have hn : ∀ᵐ r ∂dropLaw X a i, r ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [drop_support hX ha i,hn] with r hr h
  exact lt_of_le_of_ne hr.1 h.symm

def mass (X : Family n) (a : Fin n → ℝ) (i : Fin n) (x : ℝ) :=
  ∫ r in Icc (0:ℝ) (1/x), a i*r ∂dropLaw X a i

lemma mass_int (hX : Regular X) (ha : Speeds a) (i : Fin n) :
    IntegrableOn (mass X a i) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), mass X a i x) = a i := by
  have := drop_prob hX ha i
  unfold mass
  simpa only [probReal_univ,one_mul] using swap_const _ (drop_pos hX ha i) (a i)

lemma profile_mass (hX : Regular X) (ha : Speeds a) :
    (∫ x in Ioi (0:ℝ), profile X a x) = 1 := by
  rw [← ha.2]
  have eq (x : ℝ) (hx : 0 < x) : profile X a x = ∑ i, mass X a i x := by
    rw [profile_at hx,T]
    exact Finset.sum_congr rfl fun i _ => (T_term hX ha i (by positivity)).symm
  rw [setIntegral_congr_fun measurableSet_Ioi eq,
    integral_finsetSum _ (fun i _ => (mass_int hX ha i).1)]
  exact Finset.sum_congr rfl fun i _ => (mass_int hX ha i).2

lemma reciprocal_load (hX : Regular X) (ha : Speeds a) {g : ℝ} (hg : g ∈ Ioo 0 1) (i : Fin n) :
    IntegrableOn (fun x => 1 - survival X g a i (1/x)) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), 1-survival X g a i (1/x)) = a i * load X g a i := by
  have := dG_finite hX hg ha i
  have hp : ∀ᵐ r ∂dG X g a i, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (drop_pos hX ha i)
  have he : (dG X g a i).real univ = load X g a i := by
    rw [Measure.real,dG_mass hX hg ha i,ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae (density_nn hX hg ha i)
  have eq : (fun x => ∫ r in Icc (0:ℝ) (1/x), a i*r ∂dG X g a i) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => 1 - survival X g a i (1/x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact survival_single hX hg ha i (one_div_nonneg.mpr (mem_Ioi.mp hx).le)
  obtain ⟨hi,h⟩ := swap_const _ hp (a i)
  exact ⟨hi.congr eq, (integral_congr_ae eq.symm).trans
    (h.trans (by rw [he,mul_comm]))⟩

end Sharp.FO.Big
