module

public import ProphetSecretary.Proofs.FO.ArrivalSurvival
import Mathlib.Tactic.Ring

/-! Conditional selection probabilities in free-order.tex lines 378–401.
We use time −1 to denote a skipped label. The joint sample pairs each time
with its independent offer. A contribution counted below requires all rival
qualifying arrivals to be strictly later. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}

variable {g : ℝ}

def clock (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) :=
  dG X g a i + ENNReal.ofReal (1-load X g a i) • Measure.dirac (-1)

theorem clock_prob (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) (i : Fin n) : IsProbabilityMeasure (clock X g a i) := by
  constructor
  rw [clock, add_apply, dG_mass hX hg ha, smul_apply, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add (Choice.load_mem (upper hX) hX hg ha i).1
      (sub_nonneg.mpr (h i)), add_sub_cancel, ENNReal.ofReal_one]

theorem clock_integral {i : Fin n} {f : ℝ → ℝ} (hi : Integrable f (dG X g a i))
    (hf : f (-1) = 0) : (∫ t, f t ∂clock X g a i) = ∫ t, f t ∂dG X g a i := by
  have hd : Integrable f (Measure.dirac (-1)) := integrable_dirac (by finiteness)
  rw [clock, integral_add_measure hi (hd.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_dirac, hf, smul_zero, add_zero]

abbrev Pair := ℝ × ℝ

def qualifies (X : Family n) (a : Fin n → ℝ) (i : Fin n) : Set Pair :=
  {z | 0 ≤ z.1 ∧ rank (X i) z.2 ≤ a i*z.1}

theorem qual_meas (hX : Regular X) (a : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (qualifies X a i) :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le ((rank_cont hX i).measurable.comp measurable_snd)
      (measurable_const.mul measurable_fst))

def unblocked (X : Family n) (a : Fin n → ℝ) (i : Fin n) (z : Pair) : Set Pair :=
  (qualifies X a i ∩ {y | y.1 ≤ z.1})ᶜ

theorem unblocked_meas (hX : Regular X) (a : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {z : Pair × Pair | z.2 ∈ unblocked X a i z.1} :=
  (((qual_meas hX a i).preimage measurable_snd).inter
    (measurableSet_le measurable_snd.fst measurable_fst.fst)).compl

def paired (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) :=
  (clock X g a i).prod (X i)

theorem paired_prob (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) (i : Fin n) : IsProbabilityMeasure (paired X g a i) := by
  have := prob hX i
  have := clock_prob hX hg ha h i
  unfold paired
  infer_instance

theorem unblocked_real (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) (i : Fin n) (z : Pair) (hz : 0 ≤ z.1) :
    (paired X g a i).real (unblocked X a i z) = survival X g a i z.1 := by
  have := prob hX i
  have := clock_prob hX hg ha h i
  have := dG_finite hX hg ha i
  have := paired_prob hX hg ha h i
  let s := qualifies X a i ∩ {y : Pair | y.1 ≤ z.1}
  have hs : MeasurableSet s := (qual_meas hX a i).inter (measurableSet_le measurable_fst measurable_const)
  have he : (paired X g a i).real s = ∫ u in Icc 0 z.1, a i*u ∂dG X g a i := by
    let W := s.indicator (fun _ => (1:ℝ))
    have hi : Integrable W ((clock X g a i).prod (X i)) := (integrable_const _).indicator hs
    have hi' : Integrable W ((dG X g a i).prod (X i)) := (integrable_const _).indicator hs
    have hskip : (∫ x, W (-1,x) ∂X i) = 0 := by
      simp [W, s, qualifies]
    rw [← integral_indicator_one hs, paired]
    change (∫ y, W y ∂(clock X g a i).prod (X i)) = _
    rw [integral_prod _ hi, clock_integral hi'.integral_prod_left hskip,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [dG_support hX ha g i] with t ht
    by_cases htz : t ≤ z.1
    · have hq : a i*t ∈ Icc 0 1 := ⟨mul_nonneg (ha.1 i).le ht.1,
        by rw [mul_comm]; exact (le_div_iff₀ (ha.1 i)).mp ht.2⟩
      have hw : (fun x => W (t,x)) = (qualified X i (a i*t)).indicator 1 := by
        ext x
        simp [W, s, qualifies, indicator, qualified, ht.1, htz]
      rw [hw, integral_indicator_one (qualified_meas hX i _), qualified_real hX i hq,
        indicator_of_mem (show t ∈ Icc 0 z.1 from ⟨ht.1,htz⟩)]
    · simp [W,s,indicator,htz]
  rw [unblocked, measureReal_compl hs, probReal_univ, he, survival_single hX hg ha i hz,
    sub_sub_cancel]

def rivals (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) (t : ℝ) :=
  ∏ j ∈ Finset.univ.erase i, survival X g a j t

theorem rivals_mem (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) (t : ℝ) :
    rivals X g a i t ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (exp_pos _).le), Finset.prod_le_one₀
    (fun _ _ => (exp_pos _).le) fun j _ => exp_le_one_iff.mpr
      (neg_nonpos.mpr (Choice.hazard_nonneg (upper hX) hg ha j t))⟩

theorem rivals_anti (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    Antitone (rivals X g a i) := by
  intro t u htu
  exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ =>
    exp_le_exp.mpr (neg_le_neg (Choice.hazard_monotone (upper hX) hX hg ha j htu))

def valueIfPass (X : Family n) (a : Fin n → ℝ) (i : Fin n) :=
  (qualifies X a i).indicator Prod.snd

theorem value_int (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) (i : Fin n) :
    Integrable (valueIfPass X a i) (paired X g a i) := by
  have := prob hX i
  have := clock_prob hX hg ha h i
  exact ((hX.2.1.2.1 i).2.2.comp_snd _).indicator (qual_meas hX a i)

def localValue (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) (z : Pair) :=
  valueIfPass X a i z * rivals X g a i z.1

theorem local_bound (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (i : Fin n) (z : Pair) : ‖localValue X g a i z‖ ≤ ‖z.2‖ := by
  have hr := rivals_mem hX hg ha i z.1
  rw [localValue, norm_mul, Real.norm_eq_abs (rivals ..), abs_of_nonneg hr.1]
  refine (mul_le_of_le_one_right (norm_nonneg _) hr.2).trans ?_
  exact norm_indicator_le_norm_self _ _

theorem local_meas (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (i : Fin n) : Measurable (localValue X g a i) :=
  (measurable_snd.indicator (qual_meas hX a i)).mul
    ((rivals_anti hX hg ha i).measurable.comp measurable_fst)

/-- At fixed offer value, the rival factors cancel with the arrival density.
Only the tail of the drop law remains. -/
theorem local_integral (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (i : Fin n) (x : ℝ) :
    (∫ t, localValue X g a i (t,x) ∂clock X g a i) =
      g * (x * πwin X i (rank (X i) x)) := by
  have := dG_finite hX hg ha i
  have := drop_noAtoms hX ha i
  have hi : Integrable (fun t => localValue X g a i (t,x)) (dG X g a i) :=
    (integrable_const x).mono
      ((local_meas hX hg ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun t => local_bound hX hg ha i (t,x))
  have hs : localValue X g a i (-1,x) = 0 := by
    simp [localValue, valueIfPass, indicator, qualifies]
  let r := rank (X i) x / a i
  calc
    _ = ∫ t, density X g a i t * localValue X g a i (t,x) ∂dropLaw X a i := by
      rw [clock_integral hi hs, dG, weighted_integral (density_meas hX hg ha i) (density_nn hX hg ha i)]
    _ = ∫ t, (Ici r).indicator (fun _ => g*x) t ∂dropLaw X a i := by
      apply integral_congr_ae
      filter_upwards [drop_support hX ha i] with t ht
      have he : (t,x) ∈ qualifies X a i ↔ t ∈ Ici r := by
        simp [qualifies, ht.1, r, div_le_iff₀ (ha.1 i), mul_comm]
      rw [localValue, valueIfPass]
      by_cases h : t ∈ Ici r
      · rw [indicator_of_mem (he.mpr h), indicator_of_mem h, mul_left_comm, rivals,
          rival_density hX hg ha i ht.1, mul_comm]
      · rw [indicator_of_notMem (he.not.mpr h), indicator_of_notMem h, zero_mul, mul_zero]
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Ici, measureReal_congr Ioi_ae_eq_Ici.symm,
        drop_tail hX ha, smul_eq_mul]
      unfold r
      rw [mul_div_cancel₀ _ (ha.1 i).ne']
      ring

def contribution (X : Family n) (a : Fin n → ℝ) (i : Fin n) :=
  (beats i (unblocked X a)).indicator (fun x => valueIfPass X a i (x i))

theorem contribution_int (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) (i : Fin n) :
    Integrable (contribution X a i) (Measure.pi (paired X g a)) := by
  have := paired_prob hX hg ha h
  exact beats_int _ _ _ (unblocked_meas hX a) (value_int hX hg ha h i)

theorem contribution_integral (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) (i : Fin n) :
    (∫ z, contribution X a i z ∂Measure.pi (paired X g a)) =
      g * (∫ x, x * πwin X i (rank (X i) x) ∂X i) := by
  have := prob hX i
  have := clock_prob hX hg ha h i
  have := paired_prob hX hg ha h
  have hi : Integrable (localValue X g a i) ((clock X g a i).prod (X i)) :=
    ((hX.2.1.2.1 i).2.2.comp_snd _).mono (local_meas hX hg ha i).aestronglyMeasurable
      (Eventually.of_forall (local_bound hX hg ha i))
  rw [contribution, beats_integral _ i _ (unblocked_meas hX a) (value_int hX hg ha h i)]
  trans ∫ z, localValue X g a i z ∂(clock X g a i).prod (X i)
  · apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ qualifies X a i
    · exact congrArg (valueIfPass X a i z * ·) (Finset.prod_congr rfl fun j _ =>
        unblocked_real hX hg ha h j z hz.1)
    · simp [localValue,valueIfPass,hz]
  · rw [integral_prod_symm _ hi, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (local_integral hX hg ha i))

end Sharp.FO.Arrival
