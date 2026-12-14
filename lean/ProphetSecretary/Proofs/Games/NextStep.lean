module

public import ProphetSecretary.Proofs.Games.NextPolicy
public import ProphetSecretary.Proofs.Games.NextValue
public import ProphetSecretary.Proofs.Games.NextOptimal
public import ProphetSecretary.Proofs.Games.NextCompare
public import ProphetSecretary.Proofs.Games.NextBase
public import ProphetSecretary.Proofs.Games.NextAllowance

/-! Conditional on the first observation, the best immediate decision
compares its amount to the continuation value. If we reject, the remaining
error allowance covers one fewer observation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game
variable {G : Game} {B K : ℝ} {e : Event} {r : Policy} {n : ℕ}

def post (G : Game) (f : Test) (e : Event) :=
  ∫⁻ w, f (insert e (advance e.1 '' offers (rest G e) w)) ∂law (rest G e)

theorem score_nonneg {E : Set Event} (h : G.bounded B) (hb : G.bonus = 0)
    (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1 ∧ amount a ∈ Icc 0 B) (r : Policy) (u : ℝ) :
    0 ≤ G.score (first (eligible r u E)) := by
  unfold first
  split_ifs with h₁
  · have hm := hE _ h₁.exists.choose_spec.1.1
    simp only [score,hb,zero_mul,add_zero]
    exact add_nonneg hm.2.1 (mul_nonneg h.2.1 (le_min zero_le_one hm.1.1.le))
  · simpa only [score_expiry,hb,add_zero] using h.2.1

theorem post_take (h : G.bounded B) (hb : G.bonus = 0) (hν : G.ν univ < ⊤)
    (ht : e.1 ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ amount e)
    {u : ℝ} (hd : r u ∅ e) :
    post G (reward G r u) e = ENNReal.ofReal (G.J*e.1) + ENNReal.ofReal (amount e) := by
  have hw := bounded_rest h ht
  have hv := rate_rest hν e
  have := law_prob hw hv
  have hs : G.score e = G.J*e.1 + amount e := by
    simp [score,hb,elapsed,min_eq_right ht.2.le,add_comm]
  rw [← ENNReal.ofReal_add (mul_nonneg h.2.1 ht.1.le) hx,← hs]
  unfold post
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => ENNReal.ofReal (G.score e)) ?_) (by simp)
  filter_upwards [draw_ae hw hv] with w he
  exact congrArg ENNReal.ofReal (score_accept G ht (fun a ha => (he a ha).1) hd)

theorem post_reject (h : G.bounded B) (hb : G.bonus = 0) (hν : G.ν univ < ⊤)
    (ht : e.1 ∈ Ioo (0:ℝ) 1) {u : ℝ} (hd : ¬r u ∅ e) :
    post G (reward G r u) e = ENNReal.ofReal (G.J*e.1) +
      mean (rest G e) (reward (rest G e) (follows e r) u) := by
  have hw := bounded_rest h ht
  have hv := rate_rest hν e
  have := law_prob hw hv
  let c := ENNReal.ofReal (G.J * e.1)
  have hc : (∫⁻ _ : Draw, c ∂law (rest G e)) = c := by simp
  change _ = c + _
  rw [← hc,mean,← lintegral_add_left measurable_const]
  apply lintegral_congr_ae
  filter_upwards [draw_ae hw hv] with w he
  unfold reward
  rw [score_follows G ht (fun a ha => (he a ha).1) hd,
    ENNReal.ofReal_add (mul_nonneg h.2.1 ht.1.le) (score_nonneg hw hb he _ _)]

theorem post_upper (h : G.bounded B) (hb : G.bonus = 0)
    (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (ht : e.1 ∈ Ioo (0:ℝ) 1) (hd : ¬G.optimal 0 ∅ e) (K : ℝ) (n : ℕ) :
    post G (upper G K (n+1)) e =
      ENNReal.ofReal (G.J*e.1) + mean (rest G e) (upper (rest G e) K n) := by
  have hw := bounded_rest h ht
  have hv := rate_rest hν e
  have := law_prob hw hv
  let c := ENNReal.ofReal (G.J * e.1)
  have hc : (∫⁻ _ : Draw, c ∂law (rest G e)) = c := by simp
  change _ = c + _
  rw [← hc,mean,← lintegral_add_left measurable_const]
  apply lintegral_congr_ae
  filter_upwards [draw_ae hw hv] with w he
  have he' := fun a ha => (he a ha).1
  unfold upper reward allowance
  rw [score_optimal G ht he' 0 hd,
    ENNReal.ofReal_add (mul_nonneg h.2.1 ht.1.le) (score_nonneg hw hb he _ _),
    card_insert ht (offers_finite (finite_rest ha e) w) he',add_assoc]
  simp only [Nat.succ_lt_succ_iff,c]


theorem step (h : G.bounded B) (hb : G.bonus = 0)
    (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (ih : ∀ e : Event, source e ∈ G.indices → e.1 ∈ Ioo (0:ℝ) 1 →
      ENNReal.ofReal (rest G e).V ≤ mean (rest G e) (upper (rest G e) K n))
    (hr : G.Legal r) (u : ℝ) :
    NextLe G (reward G r u) (upper G K (n+1)) := by
  intro e he ht hx
  let F := rest G e
  have hw : F.bounded B := bounded_rest h ht
  have hv := rate_rest hν e
  have hd : G.optimal 0 ∅ e ↔ F.V < amount e := by
    rw [optimal,price_rest G ht]
  have hu : post G (reward G r u) e ≤
      ENNReal.ofReal (G.J*e.1) + ENNReal.ofReal (max (amount e) F.V) := by
    by_cases hr' : r u ∅ e
    · rw [post_take h hb hν ht hx hr']
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · rw [post_reject h hb hν ht hr']
      exact add_le_add le_rfl ((mean_le_V hw hb hv (legal_follows h ha hν he ht hr) u).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  refine hu.trans ?_
  by_cases ha' : G.optimal 0 ∅ e
  · rw [max_eq_left (hd.mp ha').le,← post_take h hb hν ht hx ha']
    exact lintegral_mono fun _ => le_add_right le_rfl
  · rw [max_eq_right (not_lt.mp (mt hd.mpr ha'))]
    change _ ≤ post G (upper G K (n+1)) e
    rw [post_upper h hb ha hν ht ha']
    exact add_le_add le_rfl (ih e he ht)

theorem truncate_bound (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (ha : G.active.Finite) (hν : G.ν univ < ⊤) (hK : B + G.J ≤ K) (n : ℕ) :
    ENNReal.ofReal G.V ≤ mean G (upper G K n) := by
  induction n generalizing G with
  | zero =>
    exact V_le_of_mean h hb hν fun r _ u => base h hb ha hν hK r u
  | succ n ih =>
    refine V_le_of_mean h hb hν fun r hr u =>
      compare h ha hν (obs_reward hr u) (upper_obs h hb hJ _ _) ?_
        (step h hb ha hν ?_ hr u)
    · simp [reward,upper,eligible]
    · intro e _ ht
      have hw : (rest G e).J ≤ G.J :=
        mul_le_of_le_one_left h.2.1 (sub_le_self 1 ht.1.le)
      exact ih (bounded_rest h ht) hb (mul_pos (sub_pos.mpr ht.2) hJ)
        (finite_rest ha e) (rate_rest hν e) ((add_le_add le_rfl hw).trans hK)

theorem optimal_finite (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (ha : G.active.Finite) (hν : G.ν univ < ⊤) :
    G.value G.optimal = G.V := by
  have hl := Cut.legal_opt h hb hJ
  apply le_antisymm (value_le_V h hl)
  have hn : 0 ≤ G.value G.optimal := integral_nonneg_of_ae (score_nonneg_ae h hb G.optimal)
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [ofReal_value h hb hν hl]
  have he (u : ℝ) : reward G G.optimal u = reward G G.optimal 0 := rfl
  simp_rw [he,lintegral_const,measure_univ,mul_one]
  exact ge_of_tendsto (upper_limit h hb hJ ha hν (B+G.J))
    (.of_forall (truncate_bound h hb hJ ha hν le_rfl))

theorem optimal (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) :
    G.value G.optimal = G.V :=
  Cut.optimal_of_finite h hb hJ (Time.no_ties h hJ hb) fun m =>
    optimal_finite (Cut.bounded h m) hb hJ (Cut.finite G m) (Cut.positive h m).1

end Sharp.PS.Next
