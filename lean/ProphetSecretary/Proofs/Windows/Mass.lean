module

public import ProphetSecretary.Proofs.Windows.Profile

/-! Winning masses and the independent union bound in win.tex:373–434. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile
open Percentile Length Key

variable {n : ℕ} {A : System n} (ha : A.base) (i : Fin n) (y : ℝ)

def chance (A : System n) (y : ℝ) (i : Fin n) := A.ρ i (A.x i y)
def excess (A : System n) (y : ℝ) (i : Fin n) :=
  ∫ u, pos (A.Q i u - A.x i y) ∂uniform

lemma chance_unit : chance A y i ∈ unit := ⟨measureReal_nonneg, measureReal_le_one⟩

lemma excess_nonneg : 0 ≤ excess A y i :=
  integral_nonneg (fun _ => le_max_right _ _)

include ha

lemma score_event : MeasurableSet {u | A.x i y < A.Q i u} :=
  measurableSet_lt measurable_const (meas_score A ha.2.1 i)

lemma integrable_mass :
    Integrable (fun u => A.Q i u * ind (A.x i y < A.Q i u)) uniform := by
  have hi : Integrable (A.Q i) uniform := by
    refine Integrable.of_bound (meas_score A ha.2.1 i).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (score_unit A ha.2.1 i u).1]
    exact (score_unit A ha.2.1 i u).2
  apply (hi.indicator (score_event ha i y)).congr
  exact ae_of_all _ fun u => by simp [indicator, ind]

lemma mass_bounds : A.mass y i ∈ Icc 0 (chance A y i) := by
  unfold System.mass chance System.ρ prob
  rw [← integral_indicator_one (score_event ha i y)]
  constructor
  · apply integral_nonneg
    intro u
    exact mul_nonneg (score_unit A ha.2.1 i u).1 (by unfold ind; split <;> simp)
  · apply integral_mono (integrable_mass ha i y)
      ((integrable_const (1:ℝ)).indicator (score_event ha i y))
    intro u
    by_cases h : A.x i y < A.Q i u
    · simpa [ind,h] using (score_unit A ha.2.1 i u).2
    · simp [ind,h]

lemma excess_eq : excess A y i = A.mass y i - chance A y i * A.x i y := by
  unfold excess System.mass chance System.ρ prob
  rw [← smul_eq_mul, ← integral_indicator_const _ (score_event ha i y),
    ← integral_sub (integrable_mass ha i y) ((integrable_const _).indicator (score_event ha i y))]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  by_cases h : A.x i y < A.Q i u
  · simp [ind,h,pos,max_eq_left (sub_nonneg.mpr h.le)]
  · simp [ind,h,pos,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]

lemma density_eq {y : ℝ} (hy : y ∈ unit) :
    density A i (A.time y) = chance A y i := by
  unfold density tail chance System.ρ prob
  congr 1
  ext u
  exact duration_iff ha i u hy

/-- Count a winning label only when its score is above the stated cutoff.
This is the same conditioning calculation as for the winning key. -/
lemma mass_win :
    A.mass y i = (draws n).real {v | A.wins v i ∧ A.x i y < A.Q i (v i)} := by
  let s := {u | A.x i y < A.Q i u}
  let f : (Fin n → ℝ) → ℝ := ((fun v : Fin n → ℝ => v i) ⁻¹' s).indicator 1
  have hs : MeasurableSet ((fun v : Fin n → ℝ => v i) ⁻¹' s) :=
    (score_event ha i y).preimage (measurable_pi_apply i)
  have he : {v | A.wins v i ∧ A.x i y < A.Q i (v i)} =
      {v | A.wins v i} ∩ ((fun v : Fin n → ℝ => v i) ⁻¹' s) := rfl
  rw [he, ← integral_indicator_one ((meas_wins A ha.2.1 i).inter hs), ← indicator_indicator,
    integrate_label A ha.2.1 i f (measurable_const.indicator hs) ((integrable_const _).indicator hs)]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have h : MeasurableSet {v | A.wins (Function.update v i u) i} :=
    (meas_wins A ha.2.1 i).preimage (measurable_update'.comp
      (measurable_id.prodMk measurable_const))
  have eq : (fun w => f (Function.update w i u)) = fun _ => ind (A.x i y < A.Q i u) := by
    ext w
    simp [f,s,ind,indicator]
  dsimp only
  rw [eq, integral_indicator_const _ h, win_measure A ha.2.1, smul_eq_mul]

lemma subset_bound (s : Finset (Fin n)) :
    ∑ i ∈ s, A.mass y i ≤ 1 - ∏ i ∈ s, (1 - chance A y i) := by
  let event (i : Fin n) := {v | A.wins v i ∧ A.x i y < A.Q i (v i)}
  let miss (i : Fin n) := {u | A.x i y < A.Q i u}ᶜ
  have he (i : Fin n) : MeasurableSet (event i) :=
    (meas_wins A ha.2.1 i).inter ((score_event ha i y).preimage (measurable_pi_apply i))
  have hs : MeasurableSet ((s : Set (Fin n)).pi miss) :=
    MeasurableSet.pi s.countable_toSet (fun j _ => (score_event ha j y).compl)
  have hd : Set.PairwiseDisjoint (s : Set (Fin n)) event :=
    fun _ _ _ _ h => disjoint_left.mpr fun _ hi hj => h (winner_unique A hi.1 hj.1)
  have hsub : (⋃ i ∈ s, event i) ⊆ ((s : Set (Fin n)).pi miss)ᶜ := by
    intro v hv h
    obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp hv
    exact h i hi hv.2
  have hle := measureReal_mono (μ := draws n) hsub
  rw [measureReal_compl hs, measureReal_biUnion_finset hd (fun i _ => he i)] at hle
  have hu : (draws n).real univ = 1 := by simp [measureReal_def]
  have hm : (draws n).real ((s : Set (Fin n)).pi miss) = ∏ i ∈ s, (1 - chance A y i) := by
    rw [measureReal_def, draws, Measure.pi_pi_finset, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    change uniform.real (miss j) = _
    rw [measureReal_compl (score_event ha j y)]
    simp [measureReal_def, chance, System.ρ, prob]
  rw [hu, hm] at hle
  simp_rw [fun i => mass_win ha i y]
  exact hle

end Sharp.Windows.Profile
