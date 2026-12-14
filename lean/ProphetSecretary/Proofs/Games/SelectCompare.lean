module

public import ProphetSecretary.Proofs.Games.CalLabelR
public import ProphetSecretary.Proofs.Games.Pending

/-! Comparing trial offers with and without a withheld label. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Select
open Game

variable {G : Game}

/-- Withholding a label removes its observations from each history.
This can only increase the price at which an earlier offer is accepted. -/
theorem H_le (h : G.Extremal) (j : ℕ) (_hj : j ∈ G.indices) (w : Sample) (t : ℝ) :
    G.H 0 t w → G.H j t w := by
  obtain ⟨B,hb⟩ := h.1.1
  rintro hh e ⟨⟨he,_⟩,hp⟩
  refine hh e ⟨⟨he,.inl rfl⟩,lt_of_le_of_lt ?_ hp⟩
  have hs : remaining e ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine v_mono hb hs ?_
  rintro i ⟨hi,hj,hl⟩
  exact ⟨hi,hj,fun a ha => hl a ⟨⟨ha.1.1,.inl rfl⟩,ha.2⟩⟩

/-- At the trial itself, the withheld label is excluded from pending
labels, so the continuation value is weakly lower. -/
theorem W_le (h : G.Extremal) (j : ℕ) (w : Sample) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    G.W j t w ≤ G.W 0 t w := by
  obtain ⟨B,hb⟩ := h.1.1
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩
  exact v_mono hb hs fun i hi => ⟨⟨hi.1.1,Nat.succ_ne_zero i⟩,hi.2⟩

theorem R_le (h : G.Extremal) (j : ℕ) (hj : j ∈ G.indices) (x : ℝ) :
    G.R 0 x ≤ G.R j x := by
  obtain ⟨B,hb⟩ := h.1.1
  have hn : 0 ≤ G.R j x := by
    refine integral_nonneg fun w => intervalIntegral.integral_nonneg zero_le_one fun _ _ => ?_
    unfold ind
    split <;> simp
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [Cal.R_lintegral hb h.1.2.1,Cal.R_lintegral hb h.1.2.1]
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  apply lintegral_mono_ae
  filter_upwards [hu] with t ht
  apply lintegral_mono
  intro w
  dsimp only
  split
  · rename_i hw
    rw [ite_eq_left ⟨H_le h j hj w t hw.1,(W_le h j w (Ioc_subset_Icc_self ht)).trans_lt hw.2⟩]
  · exact bot_le

end Sharp.PS.Select
