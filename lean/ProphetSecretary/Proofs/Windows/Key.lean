module

public import ProphetSecretary.Proofs.Windows.Percentile
public import Mathlib.Order.Prod.Lex.Basic

/-! Winning keys in win.tex, lines 574–601. Comparing keys from two games
requires the last coordinate even though the winner within one game depends
only on the amounts and the label priorities. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Key
open Percentile

variable {n : ℕ} (A : System n) (hX : ∀ i, Offer (A.X i))

abbrev draws (n : ℕ) := Measure.pi (fun _ : Fin n => uniform)

lemma ae_draws : ∀ᵐ u ∂draws n, ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => uniform)
    (i := i)).eventually ae_open

/-- Amounts of label j that lose the comparison against label i at amount x. -/
def rival (i j : Fin n) (x : ℝ) := if j < i then Iio x else Iic x

lemma measurable_rival (i j : Fin n) (x : ℝ) : MeasurableSet (rival i j x) := by
  unfold rival
  split
  · exact measurableSet_Iio
  · exact measurableSet_Iic

lemma mono_rival (i j : Fin n) : Monotone (rival i j) := by
  unfold rival
  intro x y h
  split
  · exact Iio_subset_Iio h
  · exact Iic_subset_Iic.mpr h

def key (i : Fin n) (u : ℝ) : ℝ ×ₗ ((Fin n)ᵒᵈ ×ₗ ℝ) :=
  toLex (quantile (A.X i) u, toLex (OrderDual.toDual i, u))

lemma key_le {j i : Fin n} (h : j ≠ i) (v u : ℝ) :
    key A j v ≤ key A i u ↔ quantile (A.X j) v ∈ rival i j (quantile (A.X i) u) := by
  simp only [key, Prod.Lex.toLex_le_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, h, false_and, or_false, rival]
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt, le_iff_lt_or_eq]

lemma wins_iff (u : Fin n → ℝ) (i : Fin n) :
    A.wins u i ↔ ∀ j, key A j (u j) ≤ key A i (u i) := by
  apply forall_congr'
  intro j
  by_cases h : j = i
  · subst j
    simp
  rw [key_le A h]
  unfold rival
  split <;> rfl

lemma winner_unique {u : Fin n → ℝ} {i j : Fin n} (hi : A.wins u i)
    (hj : A.wins u j) : i = j := by
  have he := le_antisymm ((wins_iff A u j).mp hj i) ((wins_iff A u i).mp hi j)
  exact congrArg (fun k => OrderDual.ofDual (ofLex (ofLex k).2).1) he

lemma exists_winner (hn : 0 < n) (u : Fin n → ℝ) : ∃ i, A.wins u i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => key A j (u j)) Finset.univ_nonempty
  exact ⟨i, (wins_iff A u i).mpr fun j => hi j (Finset.mem_univ _)⟩

lemma rank_eq {u : Fin n → ℝ} {i : Fin n} (h : A.wins u i) :
    A.winRank u = u i * A.Q i (u i) := by
  unfold System.winRank
  rw [Finset.sum_eq_single i]
  · simp [ind, h]
  · intro j _ hj
    have : ¬ A.wins u j := fun hj' => hj (winner_unique A hj' h)
    simp [ind, this]
  · simp

include hX

lemma mono_amount (i : Fin n) : MonotoneOn (quantile (A.X i)) (Iio 1) := by
  have := (hX i).1
  exact monotone_quantile

lemma meas_amount (i : Fin n) : Measurable (quantile (A.X i)) := by
  have := (hX i).1
  exact measurable_quantile

lemma amount_law (i : Fin n) : uniform.map (quantile (A.X i)) = A.X i := by
  have := (hX i).1
  exact map_quantile (hX i).2.1

lemma score_unit (i : Fin n) (u : ℝ) : A.Q i u ∈ unit := by
  have : ∀ j, IsProbabilityMeasure (A.X j) := fun j => (hX j).1
  refine ⟨Finset.prod_nonneg (fun _ _ => measureReal_nonneg), ?_⟩
  exact Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)

lemma mono_score (i : Fin n) : MonotoneOn (A.Q i) (Iio 1) := by
  have : ∀ j, IsProbabilityMeasure (A.X j) := fun j => (hX j).1
  intro u hu v hv huv
  exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
    fun j _ => measureReal_mono (mono_rival i j (mono_amount A hX i hu hv huv))

lemma meas_score (i : Fin n) : Measurable (A.Q i) := by
  have : ∀ j, IsProbabilityMeasure (A.X j) := fun j => (hX j).1
  unfold System.Q
  apply Finset.measurable_prod
  intro j _
  have hm : Monotone (fun x => (A.X j).real (rival i j x)) :=
    fun _ _ h => measureReal_mono (mono_rival i j h)
  exact hm.measurable.comp (meas_amount A hX i)

lemma meas_wins (i : Fin n) : MeasurableSet {u | A.wins u i} := by
  simp only [System.wins, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have hj := (meas_amount A hX j).comp (measurable_pi_apply (X := fun _ => ℝ) j)
  have hi := (meas_amount A hX i).comp (measurable_pi_apply (X := fun _ => ℝ) i)
  split
  · exact measurableSet_lt hj hi
  · exact measurableSet_le hj hi

lemma meas_rank : Measurable A.winRank := by
  unfold System.winRank
  apply Finset.measurable_sum
  intro i _
  exact ((Measurable.ite (meas_wins A hX i) measurable_const measurable_const).mul
    (measurable_pi_apply i)).mul ((meas_score A hX i).comp (measurable_pi_apply i))

lemma key_le_self (i : Fin n) {v u : ℝ} (hv : v < 1) (hu : u < 1) :
    key A i v ≤ key A i u ↔ v ≤ u := by
  simp only [key, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact le_of_not_gt fun h' => h.not_ge (mono_amount A hX i hu hv h'.le)
    · exact h
  · intro h
    rcases (mono_amount A hX i hv hu h).eq_or_lt with he | hl
    · exact .inr ⟨he,h⟩
    · exact .inl hl

omit hX in
def below (i : Fin n) (u : ℝ) :=
  {v : Fin n → ℝ | ∀ j, key A j (v j) ≤ key A i u}

/-- The probability that the largest key in a fresh game is at most the
specified key factors as the percentile times the score. -/
lemma below_measure (i : Fin n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (draws n).real (below A i u) = u * A.Q i u := by
  let s (j : Fin n) := {v | key A j v ≤ key A i u}
  have eq : below A i u = univ.pi s := by ext v; simp [below, s]
  rw [eq, measureReal_def, draws, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · have hi : s i =ᵐ[uniform] Iic u := by
      filter_upwards [ae_open] with v hv using key_le_self A hX i hv.2 hu.2
    exact (measureReal_congr hi).trans (uniform_Iic_unit (Ioo_subset_Icc_self hu))
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    have he : s j = quantile (A.X j) ⁻¹' rival i j (quantile (A.X i) u) :=
      Set.ext fun v => key_le A hj' v u
    rw [he, ← Measure.map_apply (meas_amount A hX j) (measurable_rival _ _ _), amount_law A hX]
    rfl

end Sharp.Windows.Key
