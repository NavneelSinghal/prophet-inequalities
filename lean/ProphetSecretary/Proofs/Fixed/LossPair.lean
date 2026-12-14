module

public import ProphetSecretary.Proofs.Fixed.LossTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! The two-draw comparison in fix.tex:733-765, including integrability
for the exchanges of signed integrals. -/

attribute [local instance] uniform_prob
variable {F : Reduction} {i : ℕ}

def weight (F : Reduction) (i : ℕ) (a : Pair) :=
  live F.plan a * survive F (F.labels \ {i}) a

theorem weight_meas (h : F.base) (hr : Regular F) (i : ℕ) : Measurable (weight F i) :=
  (live_meas F.plan).mul (survive_meas h hr sdiff_subset)

theorem weight_mem (h : F.base) (hr : Regular F) (i : ℕ) (a : Pair) :
    weight F i a ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := survive_mem h hr (S := F.labels \ {i}) sdiff_subset a
  unfold weight live ind
  split <;> simp [h0,h1]

theorem norm_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ‖x‖ ≤ 1 :=
  (Real.norm_of_nonneg hx.1).trans_le hx.2

def cost (F : Reduction) (i : ℕ) (a : Pair) :=
  weight F i a * ∫ y in Ioi (F.d+F.G*W F a), (1-qual F i a)*F.logTail i y - F.tail i y

theorem cost_integrable (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    Integrable (cost F i) timeLaw := by
  let m := volume.restrict (Ioi (0:ℝ))
  obtain ⟨hf,hg,_⟩ := tails_integrable h hi le_rfl
  have hh : Integrable (fun a : Pair × ℝ =>
      (1-qual F i a.1)*F.logTail i a.2 - F.tail i a.2) (timeLaw.prod m) := by
    refine ((hg.comp_snd timeLaw).bdd_mul
      ((measurable_const.sub ((qual_meas h hr hi).comp measurable_fst)).aestronglyMeasurable)
      (c := 1) ?_).sub (hf.comp_snd timeLaw)
    filter_upwards with a
    obtain ⟨h0,h1⟩ := qual_mem h hr hi a.1
    exact norm_le ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩
  let s := {a : Pair × ℝ | F.d + F.G*W F a.1 < a.2}
  have hs : MeasurableSet s := measurableSet_lt (measurable_const.add
    (measurable_const.mul ((W_meas hr).comp measurable_fst))) measurable_snd
  apply Integrable.bdd_mul _ (weight_meas h hr i).aestronglyMeasurable
    (Eventually.of_forall fun a => norm_le (weight_mem h hr i a))
  apply (hh.indicator hs).integral_prod_left.congr
  filter_upwards with a
  change (∫ y, (Ioi (F.d + F.G * W F a)).indicator
    (fun y => (1-qual F i a)*F.logTail i y - F.tail i y) y ∂m) = _
  rw [integral_indicator measurableSet_Ioi, show m = _ from rfl,
    Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (W_nonneg h hr a))]

theorem cost_eq (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    F.loss i = ∫ a, cost F i a ∂timeLaw := by
  refine average_eq (cost_integrable h hr hi) ?_
  intro z t ht
  simp only [cost, weight, W_eq ht, qual_eq ht, survive_eq ht, Reduction.threshold, mul_assoc]

abbrev draws (F : Reduction) (i : ℕ) := (F.draw i).prod (F.logDraw i)

def kernel (F : Reduction) (i : ℕ) (a xy : Pair) :=
  weight F i a * (θ F i * pos (min xy.1 xy.2 - W F a) -
    duration F a xy.1 * pos (xy.2 - W F a))

theorem pos_bound (h : F.base) (hr : Regular F) (a : Pair) {x b : ℝ} (hx : x ≤ b) :
    ‖pos (x - W F a)‖ ≤ pos (b + F.d / F.G) := by
  have hw : -W F a ≤ F.d / F.G :=
    (le_div_iff₀ (scale_pos h)).mpr (by linarith [W_nonneg h hr a])
  unfold pos
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le_max (by linarith) le_rfl

theorem kernel_meas (h : F.base) (hr : Regular F) (i : ℕ) :
    Measurable (Function.uncurry (kernel F i)) :=
  ((weight_meas h hr i).comp measurable_fst).mul
    ((measurable_const.mul (((measurable_snd.fst.min measurable_snd.snd).sub
      ((W_meas hr).comp measurable_fst)).max measurable_const)).sub
        (((duration_meas hr).comp (measurable_fst.prodMk measurable_snd.fst)).mul
          ((measurable_snd.snd.sub ((W_meas hr).comp measurable_fst)).max measurable_const)))

theorem kernel_bound (h : F.base) (hr : Regular F) (i : ℕ) (a xy : Pair)
    {b : ℝ} (hb : xy.2 ≤ b) :
    ‖kernel F i a xy‖ ≤ (‖θ F i‖+1) * pos (b + F.d / F.G) := by
  unfold kernel
  rw [norm_mul,add_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (norm_le (weight_mem h hr i a)))
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pos_bound h hr a
      ((min_le_right _ _).trans hb)) (norm_nonneg _))
    (mul_le_mul (norm_le (duration_mem F a _)) (pos_bound h hr a hb)
      (norm_nonneg _) zero_le_one)

theorem kernel_integrable (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    Integrable (Function.uncurry (kernel F i)) (timeLaw.prod (draws F i)) := by
  have := draw_prob h hi
  have := logDraw_prob h hi
  obtain ⟨B,hB,hcut⟩ := tail_cutoff h hi
  refine Integrable.of_bound (kernel_meas h hr i).aestronglyMeasurable
    ((‖θ F i‖+1) * pos (F.normalizeMark B + F.d / F.G)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
    (logDraw_le h hi hB (hcut _ le_rfl).2))] with a ha
  exact kernel_bound h hr i a.1 a.2 ha

theorem pair_eq (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    F.pairBound i = ∫ a, ∫ xy, kernel F i a xy ∂draws F i ∂timeLaw := by
  have := draw_prob h hi
  have := logDraw_prob h hi
  rw [integral_integral_swap (kernel_integrable h hr hi)]
  apply integral_congr_ae
  filter_upwards with xy
  have hh : Integrable (fun a => kernel F i a xy) timeLaw :=
    Integrable.of_bound ((kernel_meas h hr i).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
      (Eventually.of_forall fun a => kernel_bound h hr i a xy le_rfl)
  apply average_eq hh
  intro z t ht
  simp only [kernel, weight, W_eq ht, duration_eq ht, survive_eq ht, θ, mul_assoc]


theorem compare_at (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (a : Pair) :
    cost F i a ≤ F.G * F.E.pᵢ i * F.E.kᵢ i * ∫ xy, kernel F i a xy ∂draws F i := by
  have := draw_prob h hi
  have := logDraw_prob h hi
  obtain ⟨B,hB,hcut⟩ := tail_cutoff h hi
  have hb := logDraw_le h hi hB (hcut _ le_rfl).2
  have hm : Integrable (fun xy => pos (min xy.1 xy.2 - W F a)) (draws F i) := by
    refine Integrable.of_bound (C := pos (F.normalizeMark B + F.d / F.G))
      (((measurable_fst.min measurable_snd).sub measurable_const).max
        measurable_const).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with xy hxy
    exact pos_bound h hr a ((min_le_right _ _).trans hxy)
  have he : Integrable (fun x => pos (x - W F a)) (F.logDraw i) :=
    Integrable.of_bound ((measurable_id.sub measurable_const).max
      measurable_const).aestronglyMeasurable _ (hb.mono fun _ hx => pos_bound h hr a hx)
  have hd : Integrable (duration F a) (F.draw i) :=
    Integrable.of_bound ((duration_meas hr).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
        (Eventually.of_forall fun x => norm_le (duration_mem F a x))
  unfold cost kernel
  refine le_trans (mul_le_mul_of_nonneg_left (cost_le h hi (W_nonneg h hr a) (qual F i a))
    (weight_mem h hr i a).1) ?_
  rw [integral_const_mul, integral_sub (hm.const_mul _) (hd.mul_prod he), integral_const_mul,
    draws, integral_prod_mul (duration F a) (fun x => pos (x - W F a)), qual_draw h hr hi]
  exact le_of_eq (by ring)

theorem pair_regular (F : Reduction) (h : F.base) (hr : Regular F)
    (i : ℕ) (hi : i ∈ F.labels) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤ F.pairBound i := by
  have := draw_prob h hi
  have := logDraw_prob h hi
  rw [div_le_iff₀ (mul_pos (mul_pos (scale_pos h) (success_mem h hi).1) (rate_pos h hi)),
    cost_eq h hr hi, pair_eq h hr hi, mul_comm, ← integral_const_mul]
  exact integral_mono (cost_integrable h hr hi)
    ((kernel_integrable h hr hi).integral_prod_left.const_mul _) (compare_at h hr hi)

/-- ps/fix.tex:733 · lemma fix:minloss -/
theorem pair_loss (hc : PriceContinuity) (F : Reduction) (h : F.base) (hp : F.standard)
    (i : ℕ) (hi : i ∈ F.labels) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤ F.pairBound i :=
  pair_regular F h (regular hc h hp) i hi

end Sharp.Fixed.Loss
