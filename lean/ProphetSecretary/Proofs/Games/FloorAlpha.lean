module

public import ProphetSecretary.Proofs.Games.SelectLower
public import ProphetSecretary.Proofs.Games.FirstWaitBase
public import ProphetSecretary.Proofs.Games.Pending

/-! Expiry and the reach probabilities when one source is withheld. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game}

theorem alpha_lower (h : G.Extremal) (hc : G.calibrated) (j : ℕ) : 1-c ≤ G.α j := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  rw [← hc.2.2.2.2.2.1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Select.expiry_reaches hb (Cut.legal_opt hb h.1.2.1 h.2.1)] with w hw he
  rintro a ⟨⟨ha,_⟩,hp⟩
  refine hw he 1 a ⟨⟨ha,.inl rfl⟩,lt_of_le_of_lt ?_ hp⟩
  have hs : remaining a ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine v_mono hb hs ?_
  rintro i ⟨hi,hj,hl⟩
  exact ⟨hi,hj,fun b hb => hl b ⟨⟨hb.1.1,.inl rfl⟩,hb.2⟩⟩

theorem alpha_zero (h : G.Extremal) (hc : G.calibrated) : G.α 0 = 1-c := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  refine le_antisymm ?_ (alpha_lower h hc 0)
  rw [← hc.2.2.2.2.2.1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [First.times_lt_one hb] with w hw he
  have hh : G.H 0 1 w := he
  simp only [H,true_or,sep_true] at hh
  change first (eligible G.optimal 0 (G.events w)) = expiry
  unfold first
  split_ifs with hp
  · obtain ⟨a,ha⟩ := hp.exists
    exact False.elim ((hw a ha.1.1).not_ge (hh a ha.1))
  · rfl

end Sharp.PS.Floor
