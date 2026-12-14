module

public import ProphetSecretary.Proofs.Games.NextStep

/-! The first-event form of the Bellman equation. The time before the
first event contributes running reward whether or not its offer is accepted. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game
variable {G : Game} {B : ℝ} {e : Event}

theorem mean_optimal (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hν : G.ν univ < ⊤) :
    mean G (reward G G.optimal 0) = ENNReal.ofReal G.V := by
  conv_rhs => rw [← optimal h hb hJ]
  rw [ofReal_value h hb hν (Cut.legal_opt h hb hJ)]
  have he (u : ℝ) : reward G G.optimal u = reward G G.optimal 0 := rfl
  simp_rw [he,lintegral_const,measure_univ,mul_one]

theorem post_max (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hν : G.ν univ < ⊤) (ht : e.1 ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ amount e) :
    post G (reward G G.optimal 0) e =
      ENNReal.ofReal (G.J*e.1 + max (amount e) (rest G e).V) := by
  have hw := bounded_rest h ht
  have hv := rate_rest hν e
  have := law_prob hw hv
  have hd : G.optimal 0 ∅ e ↔ (rest G e).V < amount e := by
    rw [Game.optimal,price_rest G ht]
  rw [ENNReal.ofReal_add (mul_nonneg h.2.1 ht.1.le) (le_max_of_le_left hx)]
  by_cases ha : G.optimal 0 ∅ e
  · rw [max_eq_left (hd.mp ha).le,post_take h hb hν ht hx ha]
  rw [max_eq_right (not_lt.mp (mt hd.mpr ha)),
    ← mean_optimal hw hb (mul_pos (sub_pos.mpr ht.2) hJ) hv]
  let c := ENNReal.ofReal (G.J * e.1)
  have hc : (∫⁻ _ : Draw, c ∂law (rest G e)) = c := by simp
  change _ = c + _
  rw [← hc,mean,← lintegral_add_left measurable_const]
  apply lintegral_congr_ae
  filter_upwards [draw_ae hw hv] with w he
  unfold reward
  rw [score_optimal G ht (fun a ha => (he a ha).1) 0 ha,
    ENNReal.ofReal_add (mul_nonneg h.2.1 ht.1.le) (score_nonneg hw hb he _ _)]

end Sharp.PS.Next
