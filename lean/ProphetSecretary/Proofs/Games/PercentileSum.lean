module

public import ProphetSecretary.Proofs.Games.RaiseFinal

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {i j : ℕ} {y : ℝ} {μ : Law}

open Raise
def weighted (G : Game) (i j : ℕ) (x : ℝ) :=
  (1-G.meanTime i j x)*G.integratedGain i j x

theorem weighted_mono (h : Setup G i y) (j : ℕ) : Monotone (weighted G i j) := by
  intro u v huv
  rw [weighted,weighted,weighted_time h,weighted_time h]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((joint_time_int h j u).continuousOn_mul (continuousOn_const.sub continuousOn_id))
    ((joint_time_int h j v).continuousOn_mul (continuousOn_const.sub continuousOn_id))
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
  have := sample_prob h.bound
  let R := G.without (i+1)
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hw (w : Sample) : G.v ((R.without j).pending w (1-s)) s = R.W j (1-s) w := by
    rw [W,sub_sub_cancel]
    refine Trial.equivalent_V ?_ rfl rfl rfl (fun _ _ => rfl)
    ext k
    exact ⟨fun hk => ⟨hk.2.1.1,hk.2⟩,fun hk => ⟨hk.1.1,hk.2⟩⟩
  have hb : R.bounded G.V := bounded_without h.bound _
  have hm : Measurable (fun w => R.W j (1-s) w) := by
    simpa only [Function.comp_def,id_eq,W_clamp _ _ _ ht] using
      (measurable_W hb h.unit.1.2.1 j).comp (measurable_id.prodMk (measurable_const (a:=1-s)))
  have hi : Integrable (fun w => pos (v - R.W j (1-s) w)) G.sample := by
    refine Integrable.of_bound ((measurable_const.sub hm).max measurable_const).aestronglyMeasurable
      (pos v) (.of_forall fun w => ?_)
    rw [pos,Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (W_nonneg hb h.unit.1.2.1 _ _ ht)) le_rfl
  change (∫ w, pos (u-G.v ((R.without j).pending w (1-s)) s) ∂G.sample) ≤
    ∫ w, pos (v-G.v ((R.without j).pending w (1-s)) s) ∂G.sample
  simp_rw [hw]
  exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) hi
    (.of_forall fun _ => max_le_max (sub_le_sub huv le_rfl) le_rfl)


theorem total_le (h : Setup G i y) {a : ℝ}
    (ht : ∀ j ∈ G.indices, j ≠ i+1 → ∀ x ∈ Ioo 0 y, supports (G.marks j) x →
      a ≤ (1-c) * (1-G.meanTime i j x)) :
    a * G.trialSum (G.erased i y) (G.integratedGain i) ≤
      (1-c)*G.trialSum (G.erased i y) (weighted G i) := by
  have hr := (laws h).1
  let f (j : G.indices) := ∫ x, weighted G i j x ∂G.erased i y j
  let g (j : G.indices) := ∫ x, unguarded (G.raised i y) j x ∂G.erased i y j
  have hd (j : ℕ) (x : ℝ) : weighted G i j x ∈ Icc 0 (unguarded (G.raised i y) j x) :=
    after_clock h hr.2.1.1 j x
  have hi (j : G.indices) : Integrable (weighted G i j) (G.erased i y j) := by
    refine (Tadd_int h hr j.property).mono' (weighted_mono h j).measurable.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hd j x).1]
    exact (hd j x).2
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun j => integral_nonneg fun x => (hd j x).1)
    (fun j => integral_mono (hi j) (Tadd_int h hr j.property) fun x => (hd j x).2)
    (show Summable g from Tadd_sum h hr)
  rw [trialSum,trialSum,← tsum_mul_left,← tsum_mul_left]
  refine ((summable_gain h hr).mul_left a).tsum_le_tsum ?_ (hf.mul_left _)
  intro j
  simp only [← integral_const_mul]
  apply integral_mono_ae ((gain_int h hr j.property).const_mul _) ((hi j).const_mul _)
  have he : ∀ᵐ x ∂G.erased i y j, j.val ≠ i+1 ∧ x ∈ Ioo 0 y ∧ supports (G.marks j) x := by
    unfold erased
    split
    · simp
    next hj =>
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (Cal.support_ae (G.marks j))] with x hx hs
      exact ⟨hj,hx,hs⟩
  filter_upwards [he] with x hx
  rw [weighted,← mul_assoc]
  have hg : 0 ≤ G.integratedGain i j x :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => integral_nonneg fun _ => le_max_right _ _
  exact mul_le_mul_of_nonneg_right (ht j j.property hx.1 x hx.2.1 hx.2.2) hg

end Sharp.PS.Percentile
