module

public import ProphetSecretary.Model
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A Bellman comparison for arbitrary prefix rules. Before observation k, mark
each surviving path at the value of its unseen set. The increment after
revealing a label is bounded by the return from taking the better action.
That bound averages to zero by independence and permutation symmetry. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Sharp.PS.Finite

variable {n : ℕ}

theorem prob_uniform : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

abbrev Draw (n : ℕ) := (Fin n → ℝ) × ℝ
def draws (X : Family n) := (Measure.pi X).prod uniform

theorem prob_draws {X : Family n} (h : ∀ i, Offer (X i)) : IsProbabilityMeasure (draws X) := by
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (h i).1
  have := prob_uniform
  unfold draws
  infer_instance

/-- Prefix k contains exactly the positions strictly below k. -/
def suffix (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => k ≤ j.val
def unseen (σ : Order n) (k : ℕ) : Finset (Fin n) := (suffix n k).map σ.toEmbedding

@[simp] theorem mem_unseen (σ : Order n) (k : ℕ) (j : Fin n) :
    σ j ∈ unseen σ k ↔ k ≤ j.val := by
  simp [unseen, suffix]

@[simp] theorem unseen_zero (σ : Order n) : unseen σ 0 = Finset.univ := by
  ext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  simp

@[simp] theorem unseen_end (σ : Order n) : unseen σ n = ∅ := by
  ext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  simp [not_le.mpr i.isLt]

theorem unseen_next (σ : Order n) (i : Fin n) :
    unseen σ (i.val+1) = (unseen σ i.val).erase (σ i) := by
  ext j
  obtain ⟨a,rfl⟩ := σ.surjective j
  simp only [mem_unseen, Finset.mem_erase, ne_eq, σ.injective.eq_iff]
  omega

def history (σ : Order n) (i : Fin n) (z : Draw n) (j : Fin i.val) : Observation n :=
  let a := σ (j.castLT (j.isLt.trans i.isLt))
  (a, z.1 a)

abbrev take (r : Rule n) (σ : Order n) (i : Fin n) (z : Draw n) : Prop :=
  r.take i.val (history σ i z, (σ i,z.1 (σ i)), z.2) = true

def live (r : Rule n) (σ : Order n) (k : ℕ) : Set (Draw n) :=
  {z | ∀ j : Fin n, j.val < k → ¬take r σ j z}

theorem take_meas (r : Rule n) (σ : Order n) (i : Fin n) :
    MeasurableSet {z | take r σ i z} := by
  apply measurableSet_eq_fun _ measurable_const
  apply (r.measurable i.val).comp
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) ?_
  · exact measurable_const.prodMk ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_const.prodMk ((measurable_pi_apply _).comp measurable_fst)).prodMk
      measurable_snd

theorem live_meas (r : Rule n) (σ : Order n) (k : ℕ) : MeasurableSet (live r σ k) := by
  unfold live
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (take_meas r σ i).compl

theorem live_fresh (r : Rule n) (σ : Order n) (i : Fin n)
    (x y : Fin n → ℝ) (u : ℝ) (h : ∀ j, j ≠ σ i → x j = y j) :
    (x,u) ∈ live r σ i.val ↔ (y,u) ∈ live r σ i.val := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hist : history σ j (x,u) = history σ j (y,u) := by
    funext a
    unfold history
    dsimp
    rw [h _ (σ.injective.ne (Fin.ne_of_lt (show a.castLT (a.isLt.trans j.isLt) < i from
      a.isLt.trans hj)))]
  unfold take
  rw [hist]
  dsimp only
  rw [h _ (σ.injective.ne (Fin.ne_of_lt hj))]

theorem prefix_swap (σ : Order n) (i j : Fin n) (h : i.val ≤ j.val)
    (a : Fin n) (ha : a.val < i.val) : (σ * Equiv.swap i j) a = σ a := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  · exact Fin.ne_of_lt ha
  · exact Fin.ne_of_lt (ha.trans_le h)

theorem live_swap (r : Rule n) (σ : Order n) (i j : Fin n) (h : i.val ≤ j.val) :
    live r (σ * Equiv.swap i j) i.val = live r σ i.val := by
  ext z
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have hist : history (σ * Equiv.swap i j) a z = history σ a z := by
    funext b
    unfold history
    rw [prefix_swap σ i j h _ (b.isLt.trans ha)]
  unfold take
  rw [hist, prefix_swap σ i j h a ha]

theorem unseen_swap (σ : Order n) (i j : Fin n) (h : i.val ≤ j.val) :
    unseen (σ * Equiv.swap i j) i.val = unseen σ i.val := by
  ext b
  obtain ⟨a,rfl⟩ := σ.surjective b
  rw [mem_unseen]
  by_cases ha : a.val < i.val
  · conv_lhs => arg 2; rw [← prefix_swap σ i j h a ha]
    rw [mem_unseen]
  · have hh : i.val ≤ (Equiv.swap i j a).val := by
      by_cases hi : a = i
      · simpa [hi] using h
      by_cases hj : a = j
      · simp [hj]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      omega
    exact iff_of_true (by simpa using
      (mem_unseen (σ * Equiv.swap i j) i.val (Equiv.swap i j a)).mpr hh) (by omega)

/-- A function of the revealed values and the seed factors out of the expectation
over the next label. No regular conditional distributions are needed. -/
theorem integral_fresh (X : Family n) (h : ∀ i, Offer (X i)) (i : Fin n)
    (w : Draw n → ℝ) (f : ℝ → ℝ)
    (hw : ∀ x y u, (∀ j, j ≠ i → x j = y j) → w (x,u) = w (y,u))
    (hi : Integrable w (draws X)) (hf : Integrable (fun z => f (z.1 i) * w z) (draws X)) :
    (∫ z, f (z.1 i) * w z ∂draws X) = (∫ y, f y ∂X i) * ∫ z, w z ∂draws X := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have : ∀ j, IsProbabilityMeasure (X j) := fun j => (h j).1
    have := prob_uniform
    unfold draws at *
    rw [integral_prod_symm _ hf, integral_prod_symm _ hi, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have mp := (measurePreserving_piFinSuccAbove X i).symm _
    rw [← mp.integral_comp' (fun x => f (x i) * w (x,u)),
        ← mp.integral_comp' (fun x => w (x,u))]
    let w' := fun p : Fin n → ℝ => w (i.insertNth (α := fun _ => ℝ) 0 p,u)
    have hsplit : ∀ z : ℝ × (Fin n → ℝ),
        w ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm z,u) = w' z.2 := by
      intro z
      apply hw
      intro j hj
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    have hval : ∀ z : ℝ × (Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm z i = z.1 := by
      intro z
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    simp_rw [hsplit, hval]
    rw [integral_prod_mul, integral_fun_snd]
    simp

def potential (X : Family n) (r : Rule n) (σ : Order n) (k : ℕ) (z : Draw n) : ℝ :=
  if z ∈ live r σ k then bellman X (unseen σ k) else reward r σ z.1 z.2

@[simp] theorem potential_zero (X : Family n) (r : Rule n) (σ : Order n) (z : Draw n) :
    potential X r σ 0 z = bellman X Finset.univ := by
  simp [potential, live]

@[simp] theorem potential_end (X : Family n) (r : Rule n) (σ : Order n) (z : Draw n) :
    potential X r σ n z = reward r σ z.1 z.2 := by
  unfold potential
  split
  next h =>
    let s := Finset.univ.filter fun i => take r σ i z
    have hempty : ¬s.Nonempty := by
      rintro ⟨i,hi⟩
      exact h i i.isLt (Finset.mem_filter.mp hi).2
    change bellman X (unseen σ n) = if hs : s.Nonempty then z.1 (σ (s.min' hs)) else 0
    rw [dite_eq_right hempty, unseen_end, bellman]
    simp
  next => rfl

theorem reward_first (r : Rule n) (σ : Order n) (i : Fin n) (z : Draw n)
    (hl : z ∈ live r σ i.val) (ht : take r σ i z) : reward r σ z.1 z.2 = z.1 (σ i) := by
  let s := Finset.univ.filter fun j => take r σ j z
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have hm : s.min' ⟨i,hi⟩ = i := by
    refine le_antisymm (s.min'_le i hi) (s.le_min' _ i ?_)
    intro j hj
    exact le_of_not_gt fun h => hl j h (Finset.mem_filter.mp hj).2
  change (if hs : s.Nonempty then z.1 (σ (s.min' hs)) else 0) = _
  rw [dite_eq_left (show s.Nonempty from ⟨i,hi⟩), hm]

def after (X : Family n) (σ : Order n) (i : Fin n) :=
  bellman X ((unseen σ i.val).erase (σ i))

def actual (X : Family n) (r : Rule n) (σ : Order n) (i : Fin n) (z : Draw n) :=
  if take r σ i z then z.1 (σ i) else after X σ i

theorem transition (X : Family n) (r : Rule n) (σ : Order n) (i : Fin n) (z : Draw n) :
    potential X r σ (i.val+1) z = potential X r σ i.val z +
      (live r σ i.val).indicator (fun z => actual X r σ i z - bellman X (unseen σ i.val)) z := by
  by_cases hl : z ∈ live r σ i.val
  · rw [indicator_of_mem hl, potential, potential, ite_eq_left hl]
    by_cases ht : take r σ i z
    · have hnot : z ∉ live r σ (i.val+1) := fun H => H i (by omega) ht
      rw [ite_eq_right hnot, reward_first r σ i z hl ht, actual, ite_eq_left ht]
      ring
    · have hnext : z ∈ live r σ (i.val+1) := by
        intro j hj
        by_cases h : j = i
        · exact h ▸ ht
        exact hl j (by omega)
      rw [ite_eq_left hnext, actual, ite_eq_right ht, after, unseen_next]
      ring
  · have hnot : z ∉ live r σ (i.val+1) := fun H => hl fun j h => H j (by omega)
    rw [indicator_of_notMem hl, add_zero, potential, potential, ite_eq_right hl, ite_eq_right hnot]


/-- The expected change in continuation value after an optimal decision on a. -/
def gain (X : Family n) (S : Finset (Fin n)) (a : Fin n) (y : ℝ) :=
  max y (bellman X (S.erase a)) - bellman X S

def meanGain (X : Family n) (S : Finset (Fin n)) (a : Fin n) :=
  ∫ y, gain X S a y ∂X a

theorem gain_int (X : Family n) (h : ∀ i, Offer (X i)) (S : Finset (Fin n)) (a : Fin n) :
    Integrable (gain X S a) (X a) := by
  have := (h a).1
  exact ((h a).2.2.sup (integrable_const _)).sub (integrable_const _)

theorem meanGain_sum (X : Family n) (h : ∀ i, Offer (X i)) (S : Finset (Fin n))
    (hS : S.Nonempty) : ∑ a ∈ S, meanGain X S a = 0 := by
  have e : ∀ a, meanGain X S a = (∫ y, max y (bellman X (S.erase a)) ∂X a) - bellman X S := by
    intro a
    have := (h a).1
    unfold meanGain gain
    have H : Integrable (fun y => max y (bellman X (S.erase a))) (X a) :=
      (h a).2.2.sup (integrable_const _)
    rw [integral_sub H (integrable_const _)]
    simp
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_eq_zero,
    ← Finset.sum_attach, bellman.eq_1 X S, mul_div_cancel₀ _ (by exact_mod_cast hS.card_pos.ne' : (S.card:ℝ) ≠ 0)]
  rfl

/-- Average first over all choices of the next unseen position. Exchanging
it with the current position leaves both the previous observations and
the set still to come unchanged. -/
theorem sum_gain_zero (X : Family n) (h : ∀ i, Offer (X i)) (i : Fin n) (w : Order n → ℝ)
    (hw : ∀ σ j, i.val ≤ j.val → w (σ * Equiv.swap i j) = w σ) :
    ∑ σ : Order n, meanGain X (unseen σ i.val) (σ i) * w σ = 0 := by
  let f := fun (σ : Order n) (j : Fin n) => meanGain X (unseen σ i.val) (σ j) * w σ
  have he : ∀ j ∈ suffix n i.val, (∑ σ, f σ i) = ∑ σ, f σ j := by
    intro j hj
    have hle := (Finset.mem_filter.mp hj).2
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => f σ i)]
    apply Finset.sum_congr rfl
    intro σ _
    change f (σ * Equiv.swap i j) i = f σ j
    unfold f
    rw [unseen_swap σ i j hle, hw σ j hle, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hz : (∑ j ∈ suffix n i.val, ∑ σ, f σ j) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro σ _
    unfold f
    rw [← Finset.sum_mul]
    have hn : (unseen σ i.val).Nonempty := ⟨σ i, (mem_unseen ..).mpr le_rfl⟩
    have Hz := meanGain_sum X h (unseen σ i.val) hn
    rw [unseen, Finset.sum_map] at Hz
    exact mul_eq_zero_of_left Hz _
  rw [← Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul] at hz
  have hn : (suffix n i.val).Nonempty := ⟨i, by simp [suffix]⟩
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.card_pos.ne')

variable (X : Family n) (r : Rule n) (σ : Order n) (i : Fin n)

def upperStep (z : Draw n) :=
  (live r σ i.val).indicator (fun z => gain X (unseen σ i.val) (σ i) (z.1 (σ i))) z

theorem upperStep_int (h : ∀ i, Offer (X i)) : Integrable (upperStep X r σ i) (draws X) := by
  have : ∀ j, IsProbabilityMeasure (X j) := fun j => (h j).1
  have := prob_uniform
  exact (((measurePreserving_eval X (σ i)).integrable_comp_of_integrable
    (gain_int X h _ _)).comp_fst uniform).indicator (live_meas ..)

theorem expected_step (h : ∀ i, Offer (X i)) :
    ∑ τ : Order n, (∫ z, upperStep X r τ i z ∂draws X) = 0 := by
  have := prob_draws h
  let w := fun τ : Order n => (live r τ i.val).indicator (fun _ => (1:ℝ))
  have eqn : ∀ τ, (∫ z, upperStep X r τ i z ∂draws X) =
      meanGain X (unseen τ i.val) (τ i) * ∫ z, w τ z ∂draws X := by
    intro τ
    have e : upperStep X r τ i = fun z =>
        gain X (unseen τ i.val) (τ i) (z.1 (τ i)) * w τ z := by
      funext z
      by_cases hz : z ∈ live r τ i.val <;> simp [upperStep, w, hz]
    have hi := upperStep_int X r τ i h
    rw [e] at hi ⊢
    refine integral_fresh X h (τ i) (w τ) _ ?_
      ((integrable_const 1).indicator (live_meas ..)) hi
    intro x y u hxy
    simp [w, Set.indicator, live_fresh r τ i x y u hxy]
  simp_rw [eqn]
  refine sum_gain_zero X h i (fun τ => ∫ z, w τ z ∂draws X) ?_
  intro τ j hj
  simp only [w, live_swap r τ i j hj]


theorem actual_int (h : ∀ i, Offer (X i)) : Integrable (actual X r σ i) (draws X) := by
  have : ∀ j, IsProbabilityMeasure (X j) := fun j => (h j).1
  have := prob_uniform
  have := prob_draws h
  have hval : Integrable (fun z : Draw n => z.1 (σ i)) (draws X) :=
    ((measurePreserving_eval X (σ i)).integrable_comp_of_integrable (h (σ i)).2.2).comp_fst uniform
  have hp := Integrable.piecewise (take_meas r σ i).nullMeasurableSet
    hval.integrableOn (integrable_const (after X σ i)).integrableOn
  refine hp.congr (Filter.Eventually.of_forall fun z => ?_)
  by_cases hh : take r σ i z <;> simp [piecewise, actual, hh]

theorem potential_int (h : ∀ i, Offer (X i)) (k : ℕ) (hk : k ≤ n) :
    Integrable (potential X r σ k) (draws X) := by
  have := prob_draws h
  induction k with
  | zero =>
    simp_rw [show potential X r σ 0 = fun _ => bellman X Finset.univ from
      funext (potential_zero X r σ)]
    exact integrable_const _
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    change Integrable (fun z => potential X r σ (j.val+1) z) (draws X)
    simp_rw [transition]
    exact (ih (by omega)).add
      (((actual_int X r σ j h).sub (integrable_const _)).indicator (live_meas ..))

/-- A strategy can compute the unseen set from the labels already observed. -/
def rejectValue (k : ℕ) (p : (Fin k → Fin n) × Fin n) : ℝ :=
  bellman X ((Finset.univ.filter fun a => ∀ j, p.1 j ≠ a).erase p.2)

def greedy : Rule n where
  take k z := if rejectValue X k (fun j => (z.1 j).1, z.2.1.1) ≤ z.2.1.2 then true else false
  measurable k := by
    refine Measurable.ite (measurableSet_le ?_ measurable_snd.fst.snd) measurable_const measurable_const
    refine (measurable_of_finite (rejectValue X k)).comp ?_
    exact (Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst).fst).prodMk
      measurable_snd.fst.fst

theorem reject_eq (z : Draw n) :
    rejectValue X i.val ((fun j => (history σ i z j).1), σ i) = after X σ i := by
  unfold rejectValue after
  congr 2
  ext a
  obtain ⟨b,rfl⟩ := σ.surjective a
  rw [Finset.mem_filter, mem_unseen]
  simp only [Finset.mem_univ, true_and, history, ne_eq, σ.injective.eq_iff]
  constructor
  · intro h
    exact le_of_not_gt fun hbi => h ⟨b.val,hbi⟩ rfl
  · intro h j hj
    have hij : j.val = b.val := congrArg Fin.val hj
    exact (Nat.not_lt.mpr h) (hij ▸ j.isLt)

theorem greedy_actual (z : Draw n) :
    actual X (greedy X) σ i z = max (z.1 (σ i)) (after X σ i) := by
  by_cases h : after X σ i ≤ z.1 (σ i)
  · simp [actual, take, greedy, reject_eq, h]
  · simp [actual, take, greedy, reject_eq, h, max_eq_right (le_of_not_ge h)]

theorem potential_bound (z : Draw n) :
    potential X r σ (i.val+1) z ≤ potential X r σ i.val z + upperStep X r σ i z ∧
    (r = greedy X → potential X r σ (i.val+1) z =
      potential X r σ i.val z + upperStep X r σ i z) := by
  rw [transition, upperStep]
  by_cases hl : z ∈ live r σ i.val
  · rw [indicator_of_mem hl, indicator_of_mem hl]
    refine ⟨add_le_add_right ?_ _, ?_⟩
    · unfold gain
      apply sub_le_sub_right
      unfold actual after
      split
      · exact le_max_left ..
      · exact le_max_right ..
    · rintro rfl
      rw [greedy_actual]
      rfl
  · simp [hl]


def total (k : ℕ) := ∑ τ : Order n, ∫ z, potential X r τ k z ∂draws X

theorem total_step (h : ∀ i, Offer (X i)) :
    total X r (i.val+1) ≤ total X r i.val ∧
    (r = greedy X → total X r (i.val+1) = total X r i.val) := by
  let upper := fun τ z => potential X r τ i.val z + upperStep X r τ i z
  have int : ∀ τ, Integrable (upper τ) (draws X) :=
    fun τ => (potential_int X r τ h _ i.isLt.le).add (upperStep_int X r τ i h)
  have he : total X r i.val = ∑ τ, ∫ z, upper τ z ∂draws X := by
    have eq : ∀ τ, (∫ z, upper τ z ∂draws X) =
        (∫ z, potential X r τ i.val z ∂draws X) + ∫ z, upperStep X r τ i z ∂draws X :=
      fun τ => integral_add (potential_int X r τ h _ i.isLt.le) (upperStep_int X r τ i h)
    simp_rw [eq]
    rw [Finset.sum_add_distrib, expected_step X r i h, add_zero]
    rfl
  rw [he]
  refine ⟨Finset.sum_le_sum fun τ _ =>
    integral_mono (potential_int X r τ h _ i.isLt) (int τ)
      (fun z => (potential_bound X r τ i z).1), ?_⟩
  intro hr
  apply Finset.sum_congr rfl
  intro τ _
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (potential_bound X r τ i z).2 hr)

theorem total_bound (h : ∀ i, Offer (X i)) (k : ℕ) (hk : k ≤ n) :
    total X r k ≤ total X r 0 ∧ (r = greedy X → total X r k = total X r 0) := by
  induction k with
  | zero => exact ⟨le_rfl,fun _ => rfl⟩
  | succ k ih =>
    have prev := ih (by omega)
    have step := total_step X r ⟨k,hk⟩ h
    exact ⟨step.1.trans prev.1,fun hr => (step.2 hr).trans (prev.2 hr)⟩

theorem total_zero (h : ∀ i, Offer (X i)) :
    total X r 0 = (Fintype.card (Order n) : ℝ) * bellman X Finset.univ := by
  have := prob_draws h
  simp [total]

theorem total_end (h : ∀ i, Offer (X i)) :
    total X r n = ∑ τ, payoff X r τ := by
  have : ∀ j, IsProbabilityMeasure (X j) := fun j => (h j).1
  have := prob_uniform
  unfold total
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hi := potential_int X r τ h n le_rfl
  unfold draws at *
  rw [integral_prod _ hi]
  simp only [potential_end, payoff]

theorem secretary_eq (h : ∀ i, Offer (X i)) : secretary X = bellman X Finset.univ := by
  have hcard : 0 < (Fintype.card (Order n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hle : ∀ ρ : Rule n, (∑ τ, payoff X ρ τ) / (Fintype.card (Order n) : ℝ)
      ≤ bellman X Finset.univ := by
    intro ρ
    rw [div_le_iff₀ hcard, mul_comm, ← total_zero X ρ h, ← total_end X ρ h]
    exact (total_bound X ρ h n le_rfl).1
  have he : (∑ τ, payoff X (greedy X) τ) / (Fintype.card (Order n) : ℝ)
      = bellman X Finset.univ := by
    rw [div_eq_iff hcard.ne', mul_comm, ← total_zero X (greedy X) h, ← total_end X (greedy X) h]
    exact (total_bound X _ h n le_rfl).2 rfl
  have : Nonempty (Rule n) := ⟨greedy X⟩
  unfold secretary
  refine le_antisymm (ciSup_le hle) ?_
  exact he.ge.trans (le_ciSup (show BddAbove (range (fun ρ : Rule n =>
    (∑ τ, payoff X ρ τ) / (Fintype.card (Order n) : ℝ))) from
      ⟨_,forall_mem_range.mpr hle⟩) (greedy X))

end Sharp.PS.Finite
