module

public import ProphetSecretary.Proofs.FO.ArrivalSelection
public import ProphetSecretary.Proofs.Finite.Bellman
public import Mathlib.Data.Fin.Tuple.Sort

/-! The free-order arrival rule, free-order.tex lines 378–406.
For fixed arrival times, sort the labels by time and use an ordinary deterministic
rule. A time of −1 means the label is always rejected. Moving these labels to
the beginning does not change any decision. We count a contribution only from
an offer strictly earlier than all other qualifying offers, so any time ties
can only increase the payoff. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}

variable {g : ℝ}

open Sharp.PS.Finite

theorem offers_nonneg (hX : Regular X) :
    ∀ᵐ x ∂Measure.pi X, ∀ i, 0 ≤ x i := by
  have := prob hX
  exact ae_all_iff.mpr fun i => (measurePreserving_eval X i).quasiMeasurePreserving.ae
    (hX.2.1.2.1 i).2.1

def weakWin (n : ℕ) := fun _ : Fin n => fun y : ℝ => Iic y

theorem weakWin_meas (j : Fin n) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ weakWin n j z.1} :=
  measurableSet_le measurable_snd measurable_fst

def maximumSum (x : Fin n → ℝ) :=
  ∑ i, (beats i (weakWin n)).indicator (fun y => y i) x

theorem maximumSum_int (hX : Regular X) : Integrable maximumSum (Measure.pi X) := by
  have := prob hX
  exact integrable_finsetSum _ fun i _ =>
    beats_int X i _ weakWin_meas (hX.2.1.2.1 i).2.2

theorem maximumSum_integral (hX : Regular X) :
    (∫ x, maximumSum x ∂Measure.pi X) = ∑ i, ∫ y, y * πwin X i (rank (X i) y) ∂X i := by
  have := prob hX
  change (∫ x, ∑ i, (beats i (weakWin n)).indicator (fun y => id (y i)) x ∂Measure.pi X) = _
  rw [integral_finsetSum _ (fun i _ => beats_int X i _ weakWin_meas (hX.2.1.2.1 i).2.2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [beats_integral X i _ weakWin_meas (hX.2.1.2.1 i).2.2]
  apply integral_congr_ae
  filter_upwards [(hX.2.1.2.1 i).2.1] with y hy
  rw [rank, pi_at hX i hy]
  rfl

theorem max_le_sum (hX : Regular X) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sSup (insert 0 (range x)) ≤ maximumSum x := by
  have : Nonempty (Fin n) := ⟨⟨0,hX.2.1.1⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
  have hb : x ∈ beats i (weakWin n) := fun j _ => hm j (Finset.mem_univ _)
  have hn (j : Fin n) (_ : j ∈ Finset.univ) :
      0 ≤ (beats j (weakWin n)).indicator (fun y => y j) x := by
    by_cases h : x ∈ beats j (weakWin n) <;> simp [h, hx]
  have hs := Finset.single_le_sum hn hi
  rw [indicator_of_mem hb] at hs
  refine le_trans (csSup_le (insert_nonempty _ _) ?_) hs
  rintro y (rfl | ⟨j,rfl⟩)
  · exact hx _
  · exact hm j (Finset.mem_univ j)

theorem prophet_bound (hX : Regular X) :
    prophet X ≤ ∫ x, maximumSum x ∂Measure.pi X := by
  apply integral_mono_of_nonneg _ (maximumSum_int hX)
  · filter_upwards [offers_nonneg hX] with x hx using max_le_sum hX hx
  · exact Eventually.of_forall fun x => le_csSup ((finite_range x).insert 0).bddAbove
      (mem_insert _ _)

theorem reward_bounds (hX : Regular X) (ρ : Rule n) (σ : Order n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (u : ℝ) :
    reward ρ σ x u ∈ Icc 0 (maximumSum x) := by
  have hb (y : ℝ) (hy : y ∈ insert 0 (range x)) : y ≤ maximumSum x :=
    (le_csSup ((finite_range x).insert 0).bddAbove hy).trans (max_le_sum hX hx)
  unfold reward
  dsimp only
  split
  · exact ⟨hx _, hb _ (Or.inr (mem_range_self _))⟩
  · exact ⟨le_rfl, hb _ (mem_insert _ _)⟩

theorem fixed_le_freeOrder (hX : Regular X) (ρ : Rule n) (σ : Order n) :
    payoff X ρ σ ≤ freeOrder X := by
  have := uniform_prob
  have hb : BddAbove (range fun r : Rule n => payoff X r σ) := by
    refine ⟨∫ x, maximumSum x ∂Measure.pi X, ?_⟩
    rintro _ ⟨r,rfl⟩
    apply integral_mono_of_nonneg _ (maximumSum_int hX)
    · filter_upwards [offers_nonneg hX] with x hx
      calc
        _ ≤ ∫ _u, maximumSum x ∂uniform :=
          integral_mono_of_nonneg (Eventually.of_forall fun u => (reward_bounds hX r σ hx u).1)
            (integrable_const _) (Eventually.of_forall fun u => (reward_bounds hX r σ hx u).2)
        _ = _ := by simp
    · filter_upwards [offers_nonneg hX] with x hx
      exact integral_nonneg fun u => (reward_bounds hX r σ hx u).1
  unfold freeOrder
  exact (le_ciSup hb ρ).trans (le_ciSup (finite_range (fun τ => ⨆ r, payoff X r τ)).bddAbove σ)

/-- With the times fixed, the online rule only reads the current labelled offer. -/
def timeRule (hX : Regular X) (a t : Fin n → ℝ) : Rule n where
  take _ z := if (t z.2.1.1, z.2.1.2) ∈ qualifies X a z.2.1.1 then true else false
  measurable _ := by
    have hm : Measurable (fun z : Observation n =>
        if (t z.1, z.2) ∈ qualifies X a z.1 then true else false) := by
      apply measurable_from_prod_countable_right
      intro i
      exact Measurable.ite ((qual_meas hX a i).preimage (f := fun x => (t i, x))
        (measurable_const.prodMk measurable_id)) measurable_const measurable_const
    exact hm.comp measurable_snd.fst

theorem timeRule_take (hX : Regular X) (a t : Fin n → ℝ) (σ : Order n)
    (j : Fin n) (x : Fin n → ℝ) (u : ℝ) :
    take (timeRule hX a t) σ j (x,u) ↔ (t (σ j), x (σ j)) ∈ qualifies X a (σ j) := by
  simp [take,timeRule]

def selected (X : Family n) (a : Fin n → ℝ) (z : Fin n → Pair) :=
  ∑ i, contribution X a i z

theorem selected_nonneg {z : Fin n → Pair} (hz : ∀ i, 0 ≤ (z i).2) :
    0 ≤ selected X a z := by
  apply Finset.sum_nonneg
  intro i _
  unfold contribution valueIfPass
  simp only [indicator]
  split
  · split
    · exact hz i
    · exact le_rfl
  · exact le_rfl

theorem selected_le_reward (hX : Regular X) (a t : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (u : ℝ) :
    selected X a (fun i => (t i,x i)) ≤ reward (timeRule hX a t) (Tuple.sort t) x u := by
  let z := fun i => (t i, x i)
  let σ := Tuple.sort t
  let ρ := timeRule hX a t
  let first := fun i => z ∈ beats i (unblocked X a) ∧ z i ∈ qualifies X a i
  have hv (j : Fin n) (hj : ¬first j) : contribution X a j z = 0 := by
    by_cases h : z ∈ beats j (unblocked X a)
    · rw [contribution, indicator_of_mem h, valueIfPass, indicator_of_notMem
        (show z j ∉ qualifies X a j from fun hh => hj ⟨h,hh⟩)]
    · exact indicator_of_notMem h _
  change (∑ i, contribution X a i z) ≤ reward ρ σ x u
  by_cases hh : ∃ i, first i
  · obtain ⟨i, hi⟩ := hh
    obtain ⟨k,rfl⟩ := σ.surjective i
    have ht (j : Fin n) (hj : j ≠ σ k) (hq : z j ∈ qualifies X a j) : t (σ k) < t j :=
      lt_of_not_ge fun h => hi.1 j hj ⟨hq,h⟩
    have hl : (x,u) ∈ live ρ σ k.val := by
      intro j hj hq
      have hlt : j < k := hj
      exact (ht (σ j) (σ.injective.ne hlt.ne) ((timeRule_take hX a t σ j x u).mp hq)).not_ge
        (Tuple.monotone_sort t hlt.le)
    have htake : take ρ σ k (x,u) := (timeRule_take hX a t σ k x u).mpr hi.2
    have he : reward ρ σ x u = x (σ k) := reward_first ρ σ k (x,u) hl htake
    rw [he, Finset.sum_eq_single (σ k)]
    · rw [contribution, indicator_of_mem hi.1, valueIfPass, indicator_of_mem hi.2]
    · intro j _ hj
      exact hv j fun hj' => hj'.1 (σ k) hj.symm ⟨hi.2,(ht j hj hj'.2).le⟩
    · simp
  · rw [Finset.sum_eq_zero fun j _ => hv j (fun h => hh ⟨j,h⟩)]
    exact (reward_bounds hX ρ σ hx u).1

theorem fixed_times (hX : Regular X) (a t : Fin n → ℝ) :
    (∫ x, selected X a (fun i => (t i,x i)) ∂Measure.pi X) ≤ freeOrder X := by
  have := uniform_prob
  have := prob hX
  let ρ := timeRule hX a t
  let σ := Tuple.sort t
  have hi : Integrable (fun z : Draw n => reward ρ σ z.1 z.2) ((Measure.pi X).prod uniform) := by
    have hp := potential_int X ρ σ hX.2.1.2.1 n le_rfl
    rw [show potential X ρ σ n = _ from funext (potential_end X ρ σ)] at hp
    exact hp
  refine le_trans ?_ (fixed_le_freeOrder hX ρ σ)
  apply integral_mono_of_nonneg _ hi.integral_prod_left
  · filter_upwards [offers_nonneg hX, hi.prod_right_ae] with x hx hi'
    calc
      _ = ∫ _u, selected X a (fun i => (t i,x i)) ∂uniform := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi' fun u => selected_le_reward hX a t hx u
  · filter_upwards [offers_nonneg hX] with x hx using selected_nonneg (z := fun i => (t i,x i)) hx

theorem selected_int (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) :
    Integrable (selected X a) (Measure.pi (paired X g a)) :=
  integrable_finsetSum _ fun i _ => contribution_int hX hg ha h i

theorem average_fixed_times (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (h : ∀ i, load X g a i ≤ 1) :
    (∫ z, selected X a z ∂Measure.pi (paired X g a)) ≤ freeOrder X := by
  have := prob hX
  have := clock_prob hX hg ha h
  have mp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (clock X g a) X).symm _
  have hi := mp.integrable_comp_of_integrable (selected_int hX hg ha h)
  let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  change Integrable (fun z => selected X a (e z)) _ at hi
  unfold paired
  rw [← mp.integral_comp' (selected X a), integral_prod _ hi]
  calc
    _ ≤ ∫ _t, freeOrder X ∂Measure.pi (clock X g a) :=
      integral_mono hi.integral_prod_left (integrable_const _) fun t => fixed_times hX a t
    _ = _ := by simp

/-- free-order.tex, Lemma arrival. -/
theorem arrival (X : Family n) (hX : Regular X) (g : ℝ) (hg : g ∈ Ioo 0 1)
    (a : Fin n → ℝ) (ha : Speeds a) (h : ∀ i, load X g a i ≤ 1) :
    g * prophet X ≤ freeOrder X := by
  refine (mul_le_mul_of_nonneg_left (prophet_bound hX) hg.1.le).trans ?_
  refine le_trans ?_ (average_fixed_times hX hg ha h)
  unfold selected
  rw [maximumSum_integral hX, Finset.mul_sum,
    integral_finsetSum _ (fun i _ => contribution_int hX hg ha h i)]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => (contribution_integral hX hg ha h i).symm)

end Sharp.FO.Arrival
