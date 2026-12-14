module

public import ProphetSecretary.Proofs.Windows.Disintegrate

/-! The probability integral transform for the winning key in win:rank.
We use continuity of the rank distribution in place of moment determinacy. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Key
open Percentile

variable {n : ℕ} (A : System n) (hn : 0 < n) (hX : ∀ i, Offer (A.X i))

include hX

lemma rank_mono {u v : Fin n → ℝ} {i j : Fin n} (hi : A.wins u i)
    (hj : A.wins v j) (hu : u i ∈ Ioo (0 : ℝ) 1) (hv : v j ∈ Ioo (0 : ℝ) 1)
    (h : key A i (u i) ≤ key A j (v j)) : A.winRank u ≤ A.winRank v := by
  rw [rank_eq A hi, rank_eq A hj, ← below_measure A hX i hu, ← below_measure A hX j hv]
  exact measureReal_mono (fun _ hw k => (hw k).trans h)

include hn

lemma ae_rank_ne (t : ℝ) : ∀ᵐ v ∂draws n, A.winRank v ≠ t := by
  have := atomless_rank A hn hX
  exact ae_of_ae_map (meas_rank A hX).aemeasurable
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton t))

/-- The probability in the fresh game can also be evaluated by comparing ranks.
Ties in rank have probability zero, even when amounts have atoms. -/
lemma rank_fixed :
    ∀ᵐ u ∂draws n, ((draws n).map A.winRank).real (Iic (A.winRank u)) = A.winRank u := by
  filter_upwards [ae_draws] with u hu
  obtain ⟨i, hi⟩ := exists_winner A hn u
  rw [map_measureReal_apply (meas_rank A hX) measurableSet_Iic]
  refine Eq.trans (measureReal_congr (t := below A i (u i)) ?_)
    ((below_measure A hX i (hu i)).trans (rank_eq A hi).symm)
  filter_upwards [ae_draws, ae_rank_ne A hn hX (A.winRank u)] with v hv hne
  obtain ⟨j, hj⟩ := exists_winner A hn v
  constructor
  · intro h k
    apply ((wins_iff A v j).mp hj k).trans
    exact le_of_not_gt fun h' => hne (le_antisymm h
      (rank_mono A hX hi hj (hu i) (hv j) h'.le))
  · intro h
    exact rank_mono A hX hj hi (hv j) (hu i) (h j)

/-- Every value in [0,1] occurs as a cumulative probability by continuity.
Each such value is fixed by the distribution function, since the rank is
fixed almost surely and has no atoms. -/
theorem law : (draws n).map A.winRank = uniform := by
  have := atomless_rank A hn hX
  let c := fun x => ((draws n).map A.winRank).real (Iic x)
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun x =>
    tendsto_cumulative _ le_rfl (.inr (measure_singleton x))
  have hm : Monotone c := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have h0 : c 0 = 0 := by
    unfold c
    rw [map_measureReal_apply (meas_rank A hX) measurableSet_Iic,
      measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [rank_unit A hX hn, ae_rank_ne A hn hX 0] with v hv hne
    exact fun h => hne (le_antisymm h hv.1)
  have h1 : c 1 = 1 := by
    have he : A.winRank ⁻¹' Iic 1 =ᵐ[draws n] univ := by
      filter_upwards [rank_unit A hX hn] with v hv
      exact iff_of_true hv.2 (mem_univ v)
    unfold c
    rw [map_measureReal_apply (meas_rank A hX) measurableSet_Iic, measureReal_congr he]
    simp [measureReal_def]
  have hid (y : ℝ) : c (c y) = c y := by
    change ((draws n).map A.winRank).real (Iic (c y)) =
      ((draws n).map A.winRank).real (Iic y)
    rw [map_measureReal_apply (meas_rank A hX) measurableSet_Iic,
      map_measureReal_apply (meas_rank A hX) measurableSet_Iic]
    apply measureReal_congr
    filter_upwards [rank_fixed A hn hX, ae_rank_ne A hn hX (c y)] with v hv hne
    change c (A.winRank v) = A.winRank v at hv
    change A.winRank v ≤ c y ↔ A.winRank v ≤ y
    exact ⟨fun h => le_of_not_gt fun h' => hne (le_antisymm h ((hm h'.le).trans_eq hv)),
      fun h => hv.ge.trans (hm h)⟩
  apply Measure.ext_of_Iic
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change c t = uniform.real (Iic t)
  rcases le_total t 0 with ht | ht
  · rw [uniform_Iic, min_eq_right (ht.trans zero_le_one), max_eq_right ht]
    exact le_antisymm ((hm ht).trans_eq h0) measureReal_nonneg
  rcases le_total 1 t with ht' | ht'
  · rw [uniform_Iic, min_eq_left ht', max_eq_left zero_le_one]
    exact le_antisymm measureReal_le_one (h1.ge.trans (hm ht'))
  · rw [uniform_Iic_unit ⟨ht, ht'⟩]
    obtain ⟨y, _, rfl⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show t ∈ Icc (c 0) (c 1) from ⟨h0.le.trans ht, ht'.trans h1.ge⟩)
    exact hid y

end Sharp.Windows.Key
