module

public import ProphetSecretary.Proofs.IID.Recursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The threshold proof of the first bound, intro.tex lines 161–180.
For each fixed permutation we separate the value at selection into the
threshold and each reached label's excess over the threshold. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Sharp.PS.Finite

variable {n : ℕ}

def threshold (n : ℕ) (b : ℝ) : Rule n where
  take _ z := if b < z.2.1.2 then true else false
  measurable _ := Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst.snd)
    measurable_const measurable_const

variable (b : ℝ) (σ : Order n)

@[simp] theorem threshold_take (i : Fin n) (z : Draw n) :
    take (threshold n b) σ i z ↔ b < z.1 (σ i) := by
  simp [take, threshold]

def reach (k : ℕ) : Draw n → ℝ :=
  (live (threshold n b) σ k).indicator (fun _ => 1)

theorem reach_one {k : ℕ} {z : Draw n} (h : z ∈ live (threshold n b) σ k) :
    reach b σ k z = 1 := indicator_of_mem h _

theorem reach_zero {k : ℕ} {z : Draw n} (h : z ∉ live (threshold n b) σ k) :
    reach b σ k z = 0 := indicator_of_notMem h _

theorem excess_zero (z : Draw n) (i : Fin n) (h : ¬take (threshold n b) σ i z) :
    pos (z.1 (σ i)-b) = 0 := by
  rw [threshold_take] at h
  exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))

theorem threshold_decomp (z : Draw n) :
    reward (threshold n b) σ z.1 z.2 = b - b * reach b σ n z +
      ∑ i, pos (z.1 (σ i)-b) * reach b σ i.val z := by
  let r := threshold n b
  let s := Finset.univ.filter fun i => take r σ i z
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    have ht : take r σ i z := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hl : z ∈ live r σ i.val := by
      intro j hj htj
      have hji : i ≤ j := s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,htj⟩)
      omega
    have hnot : z ∉ live r σ n := fun h => h i i.isLt ht
    rw [reward_first r σ i z hl ht, reach_zero b σ hnot, Finset.sum_eq_single i]
    · have hlt := (threshold_take b σ i z).mp ht
      rw [reach_one b σ hl, pos, max_eq_left (sub_nonneg.mpr hlt.le)]
      ring
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · rw [excess_zero b σ z j (hl j hj), zero_mul]
      · have ho : z ∉ live r σ j.val := fun h => h i hj ht
        rw [reach_zero b σ ho, mul_zero]
    · simp
  · have hh (i : Fin n) : ¬take r σ i z :=
      fun hi => hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hl : z ∈ live r σ n := fun i _ => hh i
    have he : reward r σ z.1 z.2 = 0 := by
      change (if h : s.Nonempty then z.1 (σ (s.min' h)) else 0) = 0
      rw [dite_eq_right hs]
    rw [he, reach_one b σ hl, Finset.sum_eq_zero (fun i _ => by
      rw [excess_zero b σ z i (hh i), zero_mul])]
    ring

variable (X : Family n)

def excess (μ : Law) := ∫ y, pos (y-b) ∂μ

theorem excess_int {μ : Law} (h : Offer μ) : Integrable (fun y => pos (y-b)) μ := by
  have := h.1
  exact (h.2.2.sub (integrable_const b)).sup (integrable_const 0)

theorem reach_int (h : ∀ i, Offer (X i)) (k : ℕ) : Integrable (reach b σ k) (draws X) := by
  have := prob_draws h
  exact (integrable_const 1).indicator (live_meas ..)

theorem weighted_int (h : ∀ i, Offer (X i)) (i : Fin n) :
    Integrable (fun z => pos (z.1 (σ i)-b) * reach b σ i.val z) (draws X) := by
  have : ∀ i, IsProbabilityMeasure (X i) := fun j => (h j).1
  have := prob_uniform
  have hv : Integrable (fun z : Draw n => pos (z.1 (σ i)-b)) (draws X) :=
    ((measurePreserving_eval X (σ i)).integrable_comp_of_integrable
      (excess_int b (h (σ i)))).comp_fst uniform
  refine (hv.indicator (live_meas (threshold n b) σ i.val)).congr
    (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ live (threshold n b) σ i.val <;> simp [reach, hz]

theorem threshold_expectation (h : ∀ i, Offer (X i)) :
    payoff X (threshold n b) σ =
      b - b * (∫ z, reach b σ n z ∂draws X) +
      ∑ i, excess b (X (σ i)) * ∫ z, reach b σ i.val z ∂draws X := by
  have : ∀ j, IsProbabilityMeasure (X j) := fun j => (h j).1
  have := prob_uniform
  have := prob_draws h
  let r := threshold n b
  have H := potential_int X r σ h n le_rfl
  have eq : payoff X r σ = ∫ z, reward r σ z.1 z.2 ∂draws X := by
    unfold draws at H ⊢
    have HH : Integrable (fun z : Draw n => reward r σ z.1 z.2) ((Measure.pi X).prod uniform) := by
      simpa only [show potential X r σ n = fun z => reward r σ z.1 z.2 from
        funext (potential_end X r σ)] using H
    exact (integral_prod _ HH).symm
  rw [eq]
  unfold r
  simp_rw [threshold_decomp]
  have hi : Integrable (fun z => b - b * reach b σ n z) (draws X) :=
    (integrable_const _).sub ((reach_int b σ X h n).const_mul b)
  rw [integral_add hi
        (integrable_finsetSum _ fun i _ => weighted_int b σ X h i),
      integral_sub (integrable_const _) ((reach_int b σ X h n).const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => integral_fresh X h (σ i)
      (reach b σ i.val) (fun y => pos (y-b)) ?_ (reach_int b σ X h i.val)
        (weighted_int b σ X h i)
    intro x y u hxy
    simp [reach, Set.indicator, live_fresh (threshold n b) σ i x y u hxy]
  · exact fun i _ => weighted_int b σ X h i


/-- The expected sum of excesses dominates the prophet's excess. -/
theorem prophet_le_excess (h : ∀ i, Offer (X i)) (hb : 0 ≤ b) :
    prophet X ≤ b + ∑ j, excess b (X j) := by
  have : ∀ j, IsProbabilityMeasure (X j) := fun j => (h j).1
  have hi (j : Fin n) : Integrable (fun x : Fin n → ℝ => pos (x j-b)) (Measure.pi X) :=
    (measurePreserving_eval X j).integrable_comp_of_integrable (excess_int b (h j))
  have he (j : Fin n) : excess b (X j) = ∫ x, pos (x j-b) ∂Measure.pi X := by
    have mp := measurePreserving_eval X j
    have hm : Measurable (fun y : ℝ => pos (y-b)) :=
      (measurable_id.sub measurable_const).sup measurable_const
    simpa only [mp.map_eq, excess] using
      (integral_map (μ := Measure.pi X) mp.measurable.aemeasurable hm.aestronglyMeasurable)
  simp_rw [he]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  have heq : (∫ _ : Fin n → ℝ, b ∂Measure.pi X) = b := by simp
  calc
    _ ≤ ∫ x, b + ∑ j, pos (x j-b) ∂Measure.pi X := by
      refine integral_mono (IID.Finite.top_integrable h 0)
        ((integrable_const b).add (integrable_finsetSum _ (fun j _ => hi j))) ?_
      intro x
      have hpos (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ pos (x j-b) := le_max_right ..
      apply csSup_le (insert_nonempty _ _)
      rintro v (rfl | ⟨j,rfl⟩)
      · exact add_nonneg hb (Finset.sum_nonneg hpos)
      · have hbnd := Finset.single_le_sum hpos (Finset.mem_univ j)
        exact (sub_le_iff_le_add'.mp ((le_max_left (x j-b) 0).trans hbnd))
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hi j)), heq]

theorem half_payoff (h : ∀ i, Offer (X i)) (hb : 0 ≤ b) (hP : 2*b = prophet X) :
    b ≤ payoff X (threshold n b) σ := by
  let ρ := ∫ z, reach b σ n z ∂draws X
  have hρ : 0 ≤ ρ := by
    apply integral_nonneg
    intro z
    by_cases hz : z ∈ live (threshold n b) σ n <;> simp [reach, hz]
  have reaches (i : Fin n) : ρ ≤ ∫ z, reach b σ i.val z ∂draws X := by
    apply integral_mono (reach_int b σ X h n) (reach_int b σ X h i.val)
    intro z
    by_cases hz : z ∈ live (threshold n b) σ n
    · have hzi : z ∈ live (threshold n b) σ i.val := fun j hj => hz j (hj.trans i.isLt)
      rw [reach_one b σ hz, reach_one b σ hzi]
    · by_cases hi : z ∈ live (threshold n b) σ i.val <;> simp [reach,hi,hz]
  have hs : b ≤ ∑ i, excess b (X (σ i)) := by
    rw [show (∑ i, excess b (X (σ i))) = ∑ j, excess b (X j) from
      Equiv.sum_comp σ (fun j => excess b (X j))]
    linarith [prophet_le_excess b X h hb]
  rw [threshold_expectation b σ X h]
  calc
    _ = b - b*ρ + b*ρ := by ring
    _ ≤ b - b*ρ + (∑ i, excess b (X (σ i))) * ρ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hs hρ) _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact add_le_add_right (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (reaches i) (integral_nonneg fun _ => le_max_right ..)) _

theorem finite_half (hv : Valid X) : 1/2 ≤ secretary X / prophet X := by
  let b := prophet X / 2
  let r := threshold n b
  have h := hv.2.1
  have hp := hv.2.2
  have hs := (total_bound X r h n le_rfl).1
  rw [total_zero X r h, total_end X r h] at hs
  have lower : (Fintype.card (Order n) : ℝ) * b ≤ ∑ τ, payoff X r τ := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun τ _ =>
      half_payoff b τ X h (by unfold b; linarith) (by unfold b; ring))
  have hc : 0 < (Fintype.card (Order n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : b ≤ bellman X Finset.univ := (mul_le_mul_iff_right₀ hc).mp (lower.trans hs)
  rw [secretary_eq X h, le_div_iff₀ hp]
  unfold b at hh
  linarith


def ratios (n : ℕ) := {z : ℝ | ∃ X : Family n, Valid X ∧ z = secretary X / prophet X}

theorem ratios_nonempty (n : ℕ) (hn : 0 < n) : (ratios n).Nonempty := by
  cases n with
  | zero => omega
  | succ k =>
    have hd : (0:ℝ) ≤ 1 := zero_le_one
    have hμ := IID.Finite.dirac_offer hd
    refine ⟨_, anchored k 1 (Measure.dirac 1), ⟨hn,IID.Finite.anchored_offers hd hμ,?_⟩,rfl⟩
    rw [IID.Finite.prophet_eq _ hd hμ]
    exact zero_lt_one.trans_le (IID.Finite.P_ge hμ 1 k)

theorem half_psAt (n : ℕ) (hn : 0 < n) : 1/2 ≤ psAt n := by
  apply le_csInf (ratios_nonempty n hn)
  rintro _ ⟨Y,hY,rfl⟩
  exact finite_half Y hY

theorem half_c : 1/2 ≤ c := by
  unfold c
  refine le_csInf ⟨psAt 1,1,by decide,rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩
  exact half_psAt k hk

theorem c_le_psAt (n : ℕ) (hn : 0 < n) : c ≤ psAt n := by
  unfold c
  refine csInf_le ⟨1/2,?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨k,hk,rfl⟩
  exact half_psAt k hk

theorem psAt_le (hv : Valid X) : psAt n ≤ secretary X / prophet X := by
  unfold psAt
  refine csInf_le ⟨1/2,?_⟩ ⟨X,hv,rfl⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact finite_half Y hY

/-- An anchored family has n+1 offers in the unrestricted problem. -/
theorem c_le_cn (n : ℕ) : c ≤ cn n := by
  apply IID.Finite.lower_cn
  intro d hd μ hμ
  have Hp := IID.Finite.P_ge hμ d n
  by_cases hp : 0 < IID.Finite.P μ d n
  · have hv : Valid (anchored n d μ) :=
      ⟨Nat.succ_pos _,IID.Finite.anchored_offers hd hμ,
        by rw [IID.Finite.prophet_eq _ hd hμ]; exact hp⟩
    have h := (c_le_psAt (n+1) (Nat.succ_pos _)).trans (psAt_le _ hv)
    rw [IID.Finite.prophet_eq _ hd hμ, IID.Finite.secretary_eq _ hd hμ] at h
    exact (le_div_iff₀ hp).mp h
  · rw [show IID.Finite.P μ d n = 0 by linarith, mul_zero]
    exact IID.Finite.U_nonneg n hd μ

theorem c_le_C : c ≤ C := by
  unfold C
  refine le_csInf ⟨cn 1,1,by decide,rfl⟩ ?_
  rintro _ ⟨k,_,rfl⟩
  exact c_le_cn k

end Sharp.PS.Finite
