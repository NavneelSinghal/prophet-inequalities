module

public import ProphetSecretary.Proofs.Windows.Key

/-! Disintegration by the label and percentile of the winning key. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Key
open Percentile

variable {n : ℕ} (A : System n) (hn : 0 < n) (hX : ∀ i, Offer (A.X i))

/-- Resampling one coordinate preserves the product distribution. -/
lemma resample (i : Fin n) : MeasurePreserving
    (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2)
    ((draws n).prod uniform) (draws n) := by
  refine ⟨measurable_update', (Measure.pi_eq ?_).symm⟩
  intro s hs
  have he : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' univ.pi s =
      ((↑(Finset.univ.erase i) : Set (Fin n)).pi s) ×ˢ s i := by
    ext ⟨v,u⟩
    simp only [mem_preimage, mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, by simpa using h i⟩
      simpa [Function.update_of_ne hj] using h j
    · rintro ⟨hv, hu⟩ j
      by_cases hj : j = i
      · subst j; simpa using hu
      · simpa [Function.update_of_ne hj] using hv j hj
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    draws, Measure.pi_pi_finset, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

include hX

lemma win_measure (i : Fin n) (u : ℝ) :
    (draws n).real {v | A.wins (Function.update v i u) i} = A.Q i u := by
  let s (j : Fin n) := quantile (A.X j) ⁻¹' rival i j (quantile (A.X i) u)
  have he : {v | A.wins (Function.update v i u) i} =
      (↑(Finset.univ.erase i) : Set (Fin n)).pi s := by
    ext v
    simp only [mem_ofPred, wins_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_univ, and_true, Function.update_self]
    constructor
    · intro h j hj
      simpa [s, Function.update_of_ne hj, key_le A hj] using h j
    · intro h j
      by_cases hj : j = i
      · simp [hj]
      · rw [Function.update_of_ne hj, key_le A hj]
        exact h j hj
  rw [he, measureReal_def, draws, Measure.pi_pi_finset, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  unfold s
  rw [← Measure.map_apply (meas_amount A hX j) (measurable_rival _ _ _), amount_law A hX]
  rfl

lemma rank_unit (hn : 0 < n) : ∀ᵐ v ∂draws n, A.winRank v ∈ unit := by
  filter_upwards [ae_draws] with v hv
  obtain ⟨i, hi⟩ := exists_winner A hn v
  rw [rank_eq A hi]
  have h := score_unit A hX i (v i)
  exact ⟨mul_nonneg (hv i).1.le h.1, (mul_le_of_le_one_left h.1 (hv i).2.le).trans h.2⟩

lemma integrate_label (i : Fin n) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f (draws n)) :
    (∫ v, {v | A.wins v i}.indicator f v ∂draws n) =
      ∫ u, ∫ v, {w | A.wins (Function.update w i u) i}.indicator
        (fun w => f (Function.update w i u)) v ∂draws n ∂uniform := by
  let g := {v | A.wins v i}.indicator f
  have hg : Measurable g := hf.indicator (meas_wins A hX i)
  have hgi : Integrable g (draws n) := hi.indicator (meas_wins A hX i)
  have h := resample i
  calc
    _ = ∫ p, g (Function.update p.1 i p.2) ∂(draws n).prod uniform := by
      rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable, h.map_eq]
    _ = _ := integral_prod_symm _ ((h.integrable_comp hg.aestronglyMeasurable).mpr hgi)

include hn

/-- The sum over winning labels in win.tex:603. The factor Q comes from
integrating the rival coordinates after fixing the percentile. -/
lemma integrate_rank (ψ : Fn) (hm : Measurable ψ) (hb : ∃ K, ∀ x ∈ unit, |ψ x| ≤ K) :
    (∫ v, ψ (A.winRank v) ∂draws n) =
      ∑ i, ∫ u, A.Q i u * ψ (u * A.Q i u) ∂uniform := by
  let f := ψ ∘ A.winRank
  have hf : Measurable f := hm.comp (meas_rank A hX)
  have hi : Integrable f (draws n) := by
    obtain ⟨K,hK⟩ := hb
    refine Integrable.of_bound hf.aestronglyMeasurable K ?_
    filter_upwards [rank_unit A hX hn] with v hv
    exact (Real.norm_eq_abs _).trans_le (hK _ hv)
  have he (v : Fin n → ℝ) : ψ (A.winRank v) = ∑ i, {w | A.wins w i}.indicator f v := by
    obtain ⟨i, h⟩ := exists_winner A hn v
    rw [Finset.sum_eq_single i]
    · exact (indicator_of_mem (show v ∈ {w | A.wins w i} from h) f).symm
    · intro j _ hj
      exact indicator_of_notMem (fun hj' => hj (winner_unique A hj' h)) f
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi.indicator (meas_wins A hX i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integrate_label A hX i f hf hi]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  let s := {w | A.wins (Function.update w i u) i}
  have hs : MeasurableSet s := (meas_wins A hX i).preimage
    (measurable_update'.comp (measurable_id.prodMk measurable_const))
  have eq : s.indicator (fun w => f (Function.update w i u)) =
      s.indicator (fun _ => ψ (u * A.Q i u)) := by
    ext w
    by_cases hw : w ∈ s
    · simp only [indicator_of_mem hw, f, Function.comp_apply,
        rank_eq A (show A.wins (Function.update w i u) i from hw), Function.update_self]
    · simp [indicator_of_notMem hw]
  dsimp only
  rw [eq, integral_indicator_const _ hs, smul_eq_mul, win_measure A hX]

/-- Every positive-score level set of u ↦ u Q(u) has at most one element.
Zero-score percentiles have zero probability of winning. -/
lemma atomless_rank : NullSingletonClass ((draws n).map A.winRank) := by
  constructor
  intro x
  apply (measureReal_eq_zero_iff).mp
  rw [← integral_indicator_one (measurableSet_singleton x)]
  let ψ : Fn := ({x} : Set ℝ).indicator 1
  have hm : Measurable ψ := measurable_const.indicator (measurableSet_singleton _)
  have hb : ∃ K, ∀ y ∈ unit, |ψ y| ≤ K := by
    refine ⟨1, fun y _ => ?_⟩
    simp only [ψ, indicator, Pi.one_apply]
    split <;> simp
  rw [integral_map (meas_rank A hX).aemeasurable hm.aestronglyMeasurable,
    integrate_rank A hn hX ψ hm hb]
  apply Finset.sum_eq_zero
  intro i _
  let s := {u | u ∈ Ioo (0 : ℝ) 1 ∧ 0 < A.Q i u ∧ u * A.Q i u = x}
  have lt {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) : False := by
    have h := mul_lt_mul_of_pos_right huv hu.2.1
    have h' := mul_le_mul_of_nonneg_left (mono_score A hX i hu.1.2 hv.1.2 huv.le) hv.1.1.le
    exact (h.trans_le h').ne (hu.2.2.trans hv.2.2.symm)
  have hs : s.Subsingleton := fun _ hu _ hv =>
    le_antisymm (le_of_not_gt (lt hv hu)) (le_of_not_gt (lt hu hv))
  apply integral_eq_zero_of_ae
  filter_upwards [ae_open, measure_eq_zero_iff_ae_notMem.mp (hs.measure_zero uniform)] with u hu h
  by_cases he : u * A.Q i u = x
  · have hq := le_antisymm (le_of_not_gt fun hq => h ⟨hu,hq,he⟩) (score_unit A hX i u).1
    simp [hq]
  · simp [ψ, he]

end Sharp.Windows.Key
