module

public import ProphetSecretary.Proofs.Games.NextReward

/-! Relate the first arrival recursion on a single batch to the value on
the original sample space. Fixing the seed gives another legal policy
after restricting its decisions to the first acceptable time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical Sharp.Cloud

namespace Sharp.PS.Next
open Game

variable {G : Game} {B : ℝ}

theorem ofReal_value (h : G.bounded B) (hb : G.bonus = 0) (hν : G.ν univ < ⊤)
    {r : Policy} (hr : G.Legal r) :
    ENNReal.ofReal (G.value r) = ∫⁻ u, mean G (reward G r u) ∂uniform := by
  have := sample_prob h
  obtain ⟨ρ,hρ,h₁,h₂,he⟩ := law_coupling h hν
  have hm : Measurable (fun z => ENNReal.ofReal (G.score (G.play r z))) :=
    (G.measurable_score.comp hr.1).ennreal_ofReal
  rw [value,ofReal_integral_eq_lintegral_ofReal (integrable_score h hr) (score_nonneg_ae h hb r),
    lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hs : Measurable (fun w : Sample => ENNReal.ofReal (G.score (G.play r (u,w)))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hd : Measurable (fun w : Draw => reward G r u (offers G w)) := by
    simp_rw [← events_encode]
    exact hs.comp measurable_encode
  change (∫⁻ w, ENNReal.ofReal (G.score (G.play r (u,w))) ∂G.sample) =
    ∫⁻ w, reward G r u (offers G w) ∂Next.law G
  rw [← h₁.lintegral_comp hs,← h₂.lintegral_comp hd]
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  simp only [reward,play,hz]

theorem mean_le_V (h : G.bounded B) (hb : G.bonus = 0) (hν : G.ν univ < ⊤)
    {r : Policy} (hr : G.Legal r) (u : ℝ) :
    mean G (reward G r u) ≤ ENNReal.ofReal G.V := by
  let q : Policy := fun _ => earliest r u
  have hq : G.Legal q := by
    refine legal_of_decisions ?_ (.of_forall fun z hn => ?_)
    · intro e he
      have hm : Measurable (fun z : ℝ × Sample => (u,z.2)) :=
        measurable_const.prodMk measurable_snd
      exact measurable_candidates_comp (legal_earliest (G:=G) (H:=G) rfl hr) hm
        (he.comp measurable_snd)
    · obtain ⟨e,he⟩ := hn
      exact ⟨e,(firstIn_earliest r u _ _).mpr ((mem_earliest r u _ _).mp he)⟩
  have he (v : ℝ) : reward G q v = reward G r u := by
    funext E
    have hh : firstIn (eligible q v E) = firstIn (eligible r u E) :=
      funext fun _ => propext (firstIn_earliest r u E _)
    simp only [reward,first,hh]
  have hv := ENNReal.ofReal_le_ofReal (value_le_V h hq)
  rw [ofReal_value h hb hν hq] at hv
  simpa only [he,lintegral_const,measure_univ,mul_one] using hv

theorem V_le_of_mean (h : G.bounded B) (hb : G.bonus = 0) (hν : G.ν univ < ⊤)
    {y : ℝ≥0∞} (hy : ∀ r : Policy, G.Legal r → ∀ u, mean G (reward G r u) ≤ y) :
    ENNReal.ofReal G.V ≤ y := by
  by_cases ht : y = ⊤
  · exact ht.symm ▸ le_top
  rw [ENNReal.ofReal_le_iff_le_toReal ht]
  refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal ht,ofReal_value h hb hν hr]
  exact (lintegral_mono (hy r hr)).trans (by simp)

end Sharp.PS.Next
