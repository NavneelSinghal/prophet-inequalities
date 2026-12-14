module

public import ProphetSecretary.Proofs.Fixed.LossBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


variable {F : Reduction} {i : ℕ}

theorem int_ind {X : Type} [MeasurableSpace X] (μ : Measure X) {p : X → Prop}
    (hp : MeasurableSet {x | p x}) : (∫ x, ind (p x) ∂μ) = μ.real {x | p x} := by
  simpa only [Set.indicator, Pi.one_apply, mem_ofPred_eq, ind] using
    (integral_indicator_one (μ := μ) hp)

theorem ind_meas {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : MeasurableSet {x | p x}) : Measurable (fun x => ind (p x)) :=
  Measurable.ite hp measurable_const measurable_const

theorem ind_norm (p : Prop) : ‖ind p‖ ≤ 1 := by by_cases h : p <;> simp [ind, h]

/-- Integrating strict tails from an actual threshold gives the expected
positive part in normalized units times the scale. The bound B only
has to hold almost surely. -/
theorem layers (h : F.base) {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ᵐ x ∂μ, f x ≤ F.normalizeMark B) (w : ℝ) :
    (∫ y in Ioi (F.d+F.G*w), μ.real {x | F.normalizeMark y < f x}) =
      F.G * ∫ x, pos (f x - w) ∂μ := by
  let m := volume.restrict (Ioi (F.d+F.G*w))
  have hm : Integrable ((Iic B).indicator (fun _ => (1:ℝ))) m := by
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    simp [m,Measure.restrict_apply,inter_comm (Iic B),Ioi_inter_Iic]
  have hi : Integrable (fun a : ℝ × X => ind (F.normalizeMark a.1 < f a.2)) (m.prod μ) := by
    refine (hm.comp_fst μ).mono' (ind_meas (measurableSet_lt
      ((normalizeMark_meas F).comp measurable_fst) (hf.comp measurable_snd))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with a ha
    by_cases h' : a.1 ∈ Iic B
    · rw [indicator_of_mem h']; exact ind_norm _
    rw [indicator_of_notMem h']
    have hh : F.normalizeMark B ≤ F.normalizeMark a.1 :=
      div_le_div_of_nonneg_right (sub_le_sub (le_of_not_ge h') le_rfl) (scale_pos h).le
    simp [ind, not_lt.mpr (ha.trans hh)]
  have he (y : ℝ) : μ.real {x | F.normalizeMark y < f x} =
      ∫ x, ind (F.normalizeMark y < f x) ∂μ :=
    (int_ind μ (measurableSet_lt measurable_const hf)).symm
  simp_rw [he]
  rw [integral_integral_swap (f := fun y x => ind (F.normalizeMark y < f x)) hi,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he' : {y | F.normalizeMark y < f x} = Iio (F.d+F.G*f x) := by
    ext y
    simp only [Reduction.normalizeMark,mem_ofPred_eq,mem_Iio,div_lt_iff₀ (scale_pos h)]
    constructor <;> intro hy <;> linarith
  rw [int_ind _ (he' ▸ measurableSet_Iio),he',measureReal_restrict_apply measurableSet_Iio,
    Iio_inter_Ioi,Real.volume_real_Ioo,pos,mul_max_of_nonneg _ _ (scale_pos h).le]
  congr 1 <;> ring

theorem firstMoment (h : F.base) (hi : i ∈ F.labels) {w : ℝ} (hw : 0 ≤ F.d+F.G*w) :
    (∫ y in Ioi (F.d+F.G*w), F.logTail i y) =
      F.G * F.E.kᵢ i * ∫ x, pos (x - w) ∂F.logDraw i := by
  have := logDraw_prob h hi
  obtain ⟨B,hB,hcut⟩ := tail_cutoff h hi
  have he := layers h (f := id) measurable_id (logDraw_le h hi hB (hcut _ le_rfl).2) w
  simp only [id_eq] at he
  rw [mul_comm F.G (F.E.kᵢ i), mul_assoc, ← he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change _ = _ * (F.logDraw i).real (Ioi (F.normalizeMark y))
  rw [logDraw_tail h hi (hw.trans (le_of_lt hy)),mul_div_cancel₀ _ (rate_pos h hi).ne']

theorem minMoment (h : F.base) (hi : i ∈ F.labels) {w : ℝ} (hw : 0 ≤ F.d+F.G*w) :
    (∫ y in Ioi (F.d+F.G*w), F.tail i y * F.logTail i y) =
      F.G * F.E.pᵢ i * F.E.kᵢ i *
      ∫ xy, pos (min xy.1 xy.2 - w) ∂(F.draw i).prod (F.logDraw i) := by
  have := draw_prob h hi
  have := logDraw_prob h hi
  obtain ⟨B,hB,hcut⟩ := tail_cutoff h hi
  have hb : ∀ᵐ xy ∂(F.draw i).prod (F.logDraw i), min xy.1 xy.2 ≤ F.normalizeMark B :=
    (Measure.quasiMeasurePreserving_snd.ae (logDraw_le h hi hB (hcut _ le_rfl).2)).mono
      fun _ hh => (min_le_right _ _).trans hh
  have he := layers h (measurable_fst.min measurable_snd) hb w
  rw [show F.G * F.E.pᵢ i * F.E.kᵢ i = F.E.pᵢ i * F.E.kᵢ i * F.G by ring,
    mul_assoc, ← he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' := hw.trans (le_of_lt hy)
  have he' : {xy : ℝ × ℝ | F.normalizeMark y < min xy.1 xy.2} =
      Ioi (F.normalizeMark y) ×ˢ Ioi (F.normalizeMark y) := by ext; simp
  dsimp only
  rw [he',measureReal_prod_prod,draw_tail h hi hy',logDraw_tail h hi hy']
  have hp := (success_mem h hi).1
  have hk := rate_pos h hi
  field_simp


/-- The tails vanish beyond the common upper bound on the ordinary
amounts, so none of the signed tail integrals invokes the default value. -/
theorem tails_integrable (h : F.base) (hi : i ∈ F.labels) {w : ℝ} (hw : 0 ≤ w) :
    IntegrableOn (F.tail i) (Ioi w) ∧ IntegrableOn (F.logTail i) (Ioi w) ∧
    IntegrableOn (fun y => F.tail i y * F.logTail i y) (Ioi w) := by
  obtain ⟨B,hB,hcut⟩ := tail_cutoff h hi
  have hm {f : Fn} (hf : Measurable f) (hb : ∀ y ≥ 0, f y ∈ Icc 0 (F.E.kᵢ i + 1))
      (hz : ∀ y ≥ B, f y = 0) : IntegrableOn f (Ioi w) := by
    have hh : Integrable ((Iic B).indicator (fun _ => F.E.kᵢ i + 1))
        (volume.restrict (Ioi w)) := by
      apply (integrable_indicator_iff measurableSet_Iic).mpr
      refine integrableOn_const ?_
      simp [Measure.restrict_apply, inter_comm (Iic B), Ioi_inter_Iic]
    apply hh.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨hy₀,hy₁⟩ := hb y (hw.trans (le_of_lt hy))
    rw [Real.norm_of_nonneg hy₀]
    by_cases h' : y ∈ Iic B
    · rwa [indicator_of_mem h']
    · rw [indicator_of_notMem h', hz _ (le_of_not_ge h')]
  have hk := rate_pos h hi
  have h' (y : ℝ) (hy : 0 ≤ y) := (tail_mem h hi hy).2.trans (success_mem h hi).2.le
  refine ⟨hm (tail_meas h hi) (fun y hy => ⟨(tail_mem h hi hy).1,
    (h' y hy).trans (by linarith)⟩) (fun y hy => (hcut y hy).1),
    hm (log_meas h hi) (fun y hy => ⟨(log_mem h hi hy).1,
    (log_mem h hi hy).2.trans (by linarith)⟩) (fun y hy => (hcut y hy).2),
    hm ((tail_meas h hi).mul (log_meas h hi)) ?_ ?_⟩
  · intro y hy
    obtain ⟨h0,h1⟩ := log_mem h hi hy
    exact ⟨mul_nonneg (tail_mem h hi hy).1 h0,
      (mul_le_of_le_one_left h0 (h' y hy)).trans (by linarith)⟩
  · intro y hy; simp [(hcut y hy).1]

def θ (F : Reduction) (i : ℕ) := 1/2+F.E.kᵢ i/12

theorem cost_le (h : F.base) (hi : i ∈ F.labels) {w : ℝ} (hw : 0 ≤ F.d+F.G*w) (q : ℝ) :
    (∫ y in Ioi (F.d+F.G*w), (1-q)*F.logTail i y - F.tail i y) ≤
      θ F i * (F.G * F.E.pᵢ i * F.E.kᵢ i *
        ∫ xy, pos (min xy.1 xy.2 - w) ∂(F.draw i).prod (F.logDraw i)) -
      q * (F.G * F.E.kᵢ i * ∫ x, pos (x - w) ∂F.logDraw i) := by
  obtain ⟨hf,hg,hfg⟩ := tails_integrable h hi hw
  rw [← minMoment h hi hw, ← firstMoment h hi hw, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hfg.const_mul _) (hg.const_mul _)]
  refine integral_mono_ae (((hg.const_mul _).sub hf)) ((hfg.const_mul _).sub (hg.const_mul _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  dsimp only [θ]
  linarith only [scalar_tail h hi (hw.trans (le_of_lt hy))]

end Sharp.Fixed.Loss
