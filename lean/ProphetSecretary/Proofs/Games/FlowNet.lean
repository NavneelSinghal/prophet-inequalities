module

public import ProphetSecretary.Proofs.Games.Flow

/-! Subtract the payoff for waiting from the optimal policy. At every
accepted offer the score already covers this amount. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open Game Next
variable {G : Game} {B : ℝ} {e : Event}

def net (G : Game) : Test := fun E => Next.reward G G.optimal 0 E - ENNReal.ofReal G.J

theorem net_obs (h : regular G B) : Obs G (net G) :=
  Measurable.sub (obs_reward (Cut.legal_opt h.1 h.2.1 h.2.2.1) 0) measurable_const

theorem net_empty (h : regular G B) : net G ∅ = 0 := by
  simp [net,Next.reward,eligible,first,firstIn,ExistsUnique,score_expiry,h.2.1]

theorem net_add (h : regular G B) {E : Set Event}
    (ht : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) :
    net G E + ENNReal.ofReal G.J = Next.reward G G.optimal 0 E := by
  apply tsub_add_cancel_of_le
  apply ENNReal.ofReal_le_ofReal
  unfold first
  split_ifs with he
  · let a := he.exists.choose
    have ha : a ∈ eligible G.optimal 0 E := he.exists.choose_spec.1
    have hm := ht a ha.1
    have hu := (wait_le_price h.1 h.2.1 {b ∈ E | b.1 < a.1} a).trans ha.2.le
    change G.J ≤ G.score a
    simp only [remaining,max_eq_right (sub_nonneg.mpr hm.2),min_eq_right (sub_le_self 1 hm.1.le)] at hu
    simp only [score,h.2.1,zero_mul,add_zero,elapsed,min_eq_right hm.2]
    linarith
  · rw [score_expiry,h.2.1,add_zero]

theorem post_net (h : regular G B) (ht : e.1 ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ amount e) :
    post G (net G) e = ENNReal.ofReal (max (amount e) (rest G e).V - G.J*(1-e.1)) := by
  have hw := bounded_rest h.1 ht
  have hv := rate_rest h.2.2.2.1 e
  have := law_prob hw hv
  have he : post G (net G) e + ENNReal.ofReal G.J = post G (Next.reward G G.optimal 0) e := by
    have hc : ENNReal.ofReal G.J = ∫⁻ _ : Draw, ENNReal.ofReal G.J ∂law (rest G e) := by simp
    unfold post
    rw [hc,← lintegral_add_right _ measurable_const]
    apply lintegral_congr_ae
    filter_upwards [draw_ae hw hv] with w he
    apply net_add h
    rintro a (rfl | ⟨b,hb,rfl⟩)
    · exact ⟨ht.1,ht.2.le⟩
    · have hbt := (he b hb).1
      refine ⟨add_pos ht.1 (mul_pos (sub_pos.mpr ht.2) hbt.1),?_⟩
      change e.1 + (1-e.1)*b.1 ≤ 1
      linarith only [mul_le_of_le_one_right (sub_nonneg.mpr ht.2.le) hbt.2]
  have hw' : G.J*(1-e.1) ≤ (rest G e).V := by
    rw [mul_comm]
    change (rest G e).J ≤ _
    simpa only [show (rest G e).bonus = 0 from h.2.1,add_zero] using wait_le_V hw
  apply (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp
  rw [he,post_max h.1 h.2.1 h.2.2.1 h.2.2.2.1 ht hx,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (hw'.trans (le_max_right _ _))) h.1.2.1]
  congr 1
  ring


theorem mean_net (h : regular G B) :
    mean G (net G) = ENNReal.ofReal (G.V - G.J) := by
  have := law_prob h.1 h.2.2.2.1
  have hw : G.J ≤ G.V := by simpa only [h.2.1,add_zero] using wait_le_V h.1
  apply (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r:=G.J))).mp
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hw) h.1.2.1,sub_add_cancel,
    ← mean_optimal h.1 h.2.1 h.2.2.1 h.2.2.2.1]
  have hc : ENNReal.ofReal G.J = ∫⁻ _ : Draw, ENNReal.ofReal G.J ∂law G := by simp
  unfold mean
  rw [hc,← lintegral_add_right _ measurable_const]
  apply lintegral_congr_ae
  filter_upwards [draw_ae h.1 h.2.2.2.1] with w he
  exact net_add h (fun a ha => (he a ha).1)

theorem density_net (h : regular G B) (ha : G.active.Finite)
    (hj : source e ∈ G.indices) (ht : e.1 ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ amount e) :
    onAfter (G.without (source e)) (net G) e =
      ENNReal.ofReal ((1-e.1)^(G.without (source e)).active.ncard *
        exp (-(G.ν.real univ)*e.1)) *
        ENNReal.ofReal (max (amount e) (rest G e).V - G.J*(1-e.1)) := by
  have hw := Next.bounded_without h.1 (source e)
  rw [after_density hw (ha.subset (fun _ hi => hi.1)) h.2.2.2.1
    ⟨ht.1.le,ht.2⟩ _ (obs_insert (net_obs h) hj),← post_net h ht hx]
  have heq (w : Draw) : offers (G.without (source e)) w = offers (rest G e) w := by
    simp [offers,rest,Game.subset]
  have hl : Next.law (future (G.without (source e)) e.1) = Next.law (rest G e) := by
    simp [Next.law,rest,Game.subset,future]
  simp_rw [heq,hl]
  rfl

end Sharp.PS.Flow
