module

public import ProphetSecretary.Proofs.IID.Recursion
import Mathlib.Tactic.Linarith

/-! Free-order.tex lines 672–679. Backward evaluation for a fixed permutation.
The prefix independence lemma for the secretary problem also applies here. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal

namespace Sharp.FO.Finish
variable {n : ℕ} {X Y : Family n}

open PS.Finite

def fixedRule (n : ℕ) (c : ℕ → ℝ) : Rule n where
  take k z := if c (k+1) ≤ z.2.1.2 then true else false
  measurable _ := Measurable.ite (measurableSet_le measurable_const measurable_snd.fst.snd)
    measurable_const measurable_const

def state (σ : Order n) (c : ℕ → ℝ) (r : Rule n) (k : ℕ) (z : Draw n) :=
  if z ∈ live r σ k then c k else reward r σ z.1 z.2

theorem state_int (h : ∀ i, Offer (X i)) (σ : Order n) (c : ℕ → ℝ) (r : Rule n) (k : ℕ) :
    Integrable (state σ c r k) (draws X) := by
  have := prob_draws h
  have hi := potential_int X r σ h n le_rfl
  rw [show potential X r σ n = _ from funext (potential_end X r σ)] at hi
  exact Integrable.piecewise (live_meas r σ k).nullMeasurableSet
    (integrable_const _).integrableOn hi.integrableOn

theorem state_end (X : Family n) (σ : Order n) (c : ℕ → ℝ) (hc : c n = 0)
    (r : Rule n) (z : Draw n) : state σ c r n z = reward r σ z.1 z.2 := by
  rw [← potential_end X r σ z, state, potential, unseen_end, hc, bellman]
  simp only [Finset.card_empty,Nat.cast_zero,div_zero]

def advance (c : ℕ → ℝ) (i : Fin n) (x : ℝ) := max x (c (i.val+1)) - c i.val

def increment (σ : Order n) (c : ℕ → ℝ) (r : Rule n) (i : Fin n) :=
  (live r σ i.val).indicator (fun z => advance c i (z.1 (σ i)))

theorem state_bound (σ : Order n) (c : ℕ → ℝ) (r : Rule n) (i : Fin n) (z : Draw n) :
    let a := state σ c r (i.val+1) z
    let b := state σ c r i.val z + increment σ c r i z
    a ≤ b ∧ (r = fixedRule n c → a = b) := by
  dsimp only [state,increment,advance]
  by_cases hl : z ∈ live r σ i.val
  · rw [indicator_of_mem hl, ite_eq_left hl, add_sub_cancel]
    by_cases ht : take r σ i z
    · have hnot : z ∉ live r σ (i.val+1) := fun h => h i (by omega) ht
      rw [ite_eq_right hnot,reward_first r σ i z hl ht]
      refine ⟨le_max_left .., fun hr => (max_eq_left ?_).symm⟩
      simpa [take,hr,fixedRule] using ht
    · have hn : z ∈ live r σ (i.val+1) := by
        intro j hj
        by_cases h : j = i
        · exact h ▸ ht
        exact hl j (by omega)
      rw [ite_eq_left hn]
      refine ⟨le_max_right .., fun hr => (max_eq_right (le_of_not_ge ?_)).symm⟩
      simpa [take,hr,fixedRule] using ht
  · have hn : z ∉ live r σ (i.val+1) := fun h => hl fun j hj => h j (by omega)
    rw [indicator_of_notMem hl,ite_eq_right hl,ite_eq_right hn,add_zero]
    exact ⟨le_rfl,fun _ => rfl⟩

theorem change_zero (h : ∀ i, Offer (X i)) (σ : Order n) (c : ℕ → ℝ)
    (hs : ∀ i : Fin n, c i.val = ∫ y, max y (c (i.val+1)) ∂X (σ i))
    (r : Rule n) (i : Fin n) :
    Integrable (increment σ c r i) (draws X) ∧ (∫ z, increment σ c r i z ∂draws X) = 0 := by
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (h i).1
  have := prob_uniform
  have := prob_draws h
  have hi := IID.Finite.step_integrable (h (σ i)) (c (i.val+1))
  have hi' : Integrable (advance c i) (X (σ i)) := hi.sub (integrable_const _)
  have ht : Integrable (increment σ c r i) (draws X) :=
    (((measurePreserving_eval X (σ i)).integrable_comp_of_integrable hi').comp_fst
      uniform).indicator (live_meas ..)
  refine ⟨ht,?_⟩
  let w := (live r σ i.val).indicator (fun _ => (1:ℝ))
  have he : increment σ c r i = fun z => advance c i (z.1 (σ i)) * w z := by
    funext z
    by_cases hz : z ∈ live r σ i.val <;> simp [increment, w, hz]
  rw [he] at ht ⊢
  have hw (x y : Fin n → ℝ) (u : ℝ) (hxy : ∀ j, j ≠ σ i → x j = y j) :
      w (x,u) = w (y,u) := by simp [w,indicator,live_fresh r σ i x y u hxy]
  have haz : (∫ y, advance c i y ∂X (σ i)) = 0 := by
    unfold advance
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
      ← hs i,sub_self]
  rw [integral_fresh X h (σ i) w _ hw ((integrable_const _).indicator (live_meas ..)) ht,
      haz,zero_mul]

theorem fixed_rule_bound (h : ∀ i, Offer (X i)) (σ : Order n) (c : ℕ → ℝ) (hc : c n = 0)
    (hs : ∀ i : Fin n, c i.val = ∫ y, max y (c (i.val+1)) ∂X (σ i)) (r : Rule n) :
    payoff X r σ ≤ c 0 ∧ (r = fixedRule n c → payoff X r σ = c 0) := by
  have := prob_draws h
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (h i).1
  have := prob_uniform
  let v := fun k => ∫ z, state σ c r k z ∂draws X
  have hv (k : ℕ) (hk : k ≤ n) : v k ≤ c 0 ∧ (r = fixedRule n c → v k = c 0) := by
    induction k with
    | zero => simp [v,state,live]
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨hi,hz⟩ := change_zero h σ c hs r i
      obtain ⟨hp,he⟩ := ih (by omega)
      have hh : (∫ z, state σ c r k z + increment σ c r i z ∂draws X) = v k := by
        rw [integral_add (state_int h σ c r k) hi,hz,add_zero]
      constructor
      · exact le_trans (integral_mono (state_int h σ c r (k+1))
          ((state_int h σ c r k).add hi) (fun z => (state_bound σ c r i z).1)) (hh.le.trans hp)
      · intro hr
        refine Eq.trans ?_ (hh.trans (he hr))
        exact integral_congr_ae (Eventually.of_forall fun z => (state_bound σ c r i z).2 hr)
  have he : v n = payoff X r σ := by
    unfold v draws
    rw [integral_prod _ (state_int h σ c r n)]
    simp only [state_end X σ c hc,payoff]
  exact he ▸ hv n le_rfl

theorem fixed_eq (h : ∀ i, Offer (X i)) (σ : Order n) (c : ℕ → ℝ) (hc : c n = 0)
    (hs : ∀ i : Fin n, c i.val = ∫ y, max y (c (i.val+1)) ∂X (σ i)) :
    (⨆ r, payoff X r σ) = c 0 := by
  let r := fixedRule n c
  have hb (ρ : Rule n) := (fixed_rule_bound h σ c hc hs ρ).1
  have hr := (fixed_rule_bound h σ c hc hs r).2 rfl
  have : Nonempty (Rule n) := ⟨r⟩
  exact le_antisymm (ciSup_le hb)
    (hr.ge.trans (le_ciSup (f := fun ρ => payoff X ρ σ) ⟨c 0,by rintro _ ⟨ρ,rfl⟩; exact hb ρ⟩ r))

end Sharp.FO.Finish
