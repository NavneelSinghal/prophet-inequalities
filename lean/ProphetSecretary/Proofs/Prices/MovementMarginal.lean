module

public import ProphetSecretary.Proofs.Prices.MovementFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Marginal value of a label, ran.tex:585–606.
Use the chord θ v of min(a,v) at the terminal price throughout
the shorter horizons and smaller pending sets. The first-arrival
equation accounts for the simulated label's gain once. At the other
arrivals the rejection price increases and hence their gain decreases.
The thinning inequality supplies the factor of one half. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Movement
open PS PS.Flow Game

variable {G : Game} {i : ℕ} {S : Finset ℕ} {B t s a θ : ℝ}

def mean (G : Game) (i : ℕ) := ∫ y, y ∂G.law i

theorem mean_nonneg (ho : Offer (G.law i)) : 0 ≤ mean G i :=
  integral_nonneg_of_ae ho.2.1

theorem mean_pos_part (ho : Offer (G.law i)) :
    (∫ y in Ioi 0, y ∂G.law i) = mean G i := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ho.2.1] with x hx
  exact fun hn => le_antisymm (le_of_not_gt hn) hx

theorem mean_eq (ho : Offer (G.law i)) :
    mean G i = success G i * (mean G i / success G i) := by
  by_cases hp : success G i = 0
  · have := ho.1
    have hm := (measureReal_eq_zero_iff (measure_ne_top (G.law i) (Ioi 0))).mp hp
    rw [hp, zero_mul, ← mean_pos_part ho, Measure.restrict_eq_zero.mpr hm, integral_zero_measure]
  · exact (mul_div_cancel₀ _ hp).symm

theorem gain_le (ho : Offer (G.law i)) (hl : ∀ᵐ y ∂G.law i, y = 0 ∨ a ≤ y)
    {v : ℝ} (hv : 0 ≤ v) (hθ : θ ∈ Icc 0 1) (ha : θ*v ≤ a) :
    gain (G.law i) v ≤ mean G i - success G i * (θ*v) := by
  have := ho.1
  have hv' : Integrable (fun y => pos (y-v)) (G.law i) :=
    (ho.2.2.sub (integrable_const v)).sup (integrable_const (0:ℝ))
  have hi : Integrable (fun y => y) ((G.law i).restrict (Ioi 0)) := ho.2.2.integrableOn
  have he : gain (G.law i) v = ∫ y in Ioi 0, pos (y-v) ∂G.law i := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact .of_forall fun _ hn => max_eq_right (sub_nonpos.mpr ((le_of_not_gt hn).trans hv))
  rw [he,← mean_pos_part ho,success,← smul_eq_mul,← setIntegral_const,
    ← integral_sub hi (integrable_const _)]
  refine integral_mono_ae hv'.integrableOn (hi.sub (integrable_const _)) ?_
  filter_upwards [ae_restrict_of_ae hl,ae_restrict_mem measurableSet_Ioi] with y hy hy'
  have hy₀ : 0 < y := hy'
  exact max_le (sub_le_sub_left (mul_le_of_le_one_left hv hθ.2) y)
    (sub_nonneg.mpr (ha.trans (hy.resolve_left hy₀.ne')))

theorem mean_ge (ho : Offer (G.law i)) (hl : ∀ᵐ y ∂G.law i, y = 0 ∨ a ≤ y)
    (ha : 0 < a) : success G i * a ≤ mean G i := by
  have hc := gain_le ho hl ha.le (right_mem_Icc.mpr zero_le_one) (one_mul a).le
  rw [one_mul] at hc
  exact sub_nonneg.mp ((show 0 ≤ gain (G.law i) a from integral_nonneg
    (fun _ => le_max_right _ _)).trans hc)

private theorem marginal_rate (h : regular G B) (hν : G.ν = 0) (hj : G.J = 1)
    (hi : i ∈ G.active) (hl : ∀ᵐ y ∂G.law i, y = 0 ∨ a ≤ y)
    (hS : (S : Set ℕ) ⊆ G.active) (hnS : i ∉ S)
    (hs : s ∈ Ioc (0:ℝ) 1) (hθ : θ ∈ Icc 0 1) (ha : θ * continuation G S s ≤ a)
    (ih : ∀ j ∈ S, continuation G (insert i (S.erase j)) s ≤
      mean G i + (1-success G i*θ/2) * continuation G (S.erase j) s) :
    let w := 1-success G i*θ/2
    s*(income G (insert i S) s - w*income G S s) ≤
      -((S.card+1:ℕ):ℝ)*(continuation G (insert i S) s -
        (mean G i+w*continuation G S s)) := by
  intro w
  have hgain := gain_le (h.1.2.2.1 i hi).1 hl (current_nonneg h S hs) hθ ha
  have hp : 0 ≤ success G i := measureReal_nonneg
  have hb := mul_le_mul_of_nonneg_left (thinning h hν hj hS hs)
    (div_nonneg (mul_nonneg hp hθ.1) (by norm_num : (0:ℝ) ≤ 2))
  have h₀ : (∑ j ∈ S, benefit G (insert i S) s j) ≤ ∑ j ∈ S, benefit G S s j := by
    apply Finset.sum_le_sum
    intro j hj'
    unfold benefit
    exact gain_anti (h.1.2.2.1 j (hS hj')).1
      (v_mono h.1 (Ioc_subset_Icc_self hs) (Finset.coe_subset.mpr
        (Finset.erase_subset_erase j (Finset.subset_insert i S))))
  have h₁ : (∑ j ∈ S, continuation G ((insert i S).erase j) s) ≤
      ∑ j ∈ S, (mean G i + w*continuation G (S.erase j) s) := by
    apply Finset.sum_le_sum
    intro j hj'
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact hnS hj' : i ≠ j)]
    exact ih _ hj'
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  rw [mul_sub,mul_left_comm s w,income_eq hν hj _ hs.1,income_eq hν hj _ hs.1,
    Finset.sum_insert hnS, Finset.sum_insert hnS, Finset.erase_insert hnS,
    Finset.card_insert_of_notMem hnS, show benefit G (insert i S) s i =
      gain (G.law i) (continuation G S s) by rw [benefit, Finset.erase_insert hnS]]
  push_cast
  unfold w at *
  linarith only [hgain,hb,h₀,h₁]

theorem chord_gain (h : regular G B) (hν : G.ν = 0) (hj : G.J = 1)
    (hi : i ∈ G.active) (hl : ∀ᵐ y ∂G.law i, y = 0 ∨ a ≤ y)
    (hS : (S : Set ℕ) ⊆ G.active) (hnS : i ∉ S)
    (ht : t ∈ Ioc (0:ℝ) 1) (hθ : θ ∈ Icc 0 1) (ha : θ * continuation G S t ≤ a) :
    continuation G (insert i S) t ≤
      mean G i + (1-success G i*θ/2)*continuation G S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    let w := 1-success G i*θ/2
    let D (s : ℝ) := continuation G (insert i S) s - (mean G i+w*continuation G S s)
    have hc : ContinuousOn D (Icc 0 1) :=
      (Cut.continuous_v h.1 h.2.1 (insert i S : Finset ℕ)).sub
        (continuousOn_const.add (continuousOn_const.mul (Cut.continuous_v h.1 h.2.1 S)))
    apply sub_nonpos.mp
    refine compare_until (D := D) (d := fun s => income G (insert i S) s - w*income G S s)
      (n := S.card+1) ht hc (by omega) ?_ ?_
    · intro s hs
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans_le ht.2⟩
      have hI := insert_sub hi hS
      exact (hasDerivAt_income h hI (first_equation _ _ h _ hI) hs').fun_sub
        (((hasDerivAt_income h hS (first_equation _ _ h _ hS) hs').const_mul w).const_add _)
    · intro s hs
      have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans ht.2⟩
      have hm (R : Finset ℕ) (hR : R ⊆ S) : θ*continuation G R s ≤ a :=
        (mul_le_mul_of_nonneg_left (sub_value h hS ht (Ioo_subset_Ioc_self hs) hR) hθ.1).trans ha
      refine marginal_rate h hν hj hi hl hS hnS hs' hθ (hm S le_rfl) ?_
      intro j hj'
      exact ih _ (Finset.erase_ssubset hj') (erase_sub hS j)
        (fun h' => hnS (Finset.mem_of_mem_erase h')) hs' (hm _ (Finset.erase_subset _ _))

theorem marginal_gain (h : regular G B) (hν : G.ν = 0) (hj : G.J = 1)
    (hi : i ∈ G.active) (hl : ∀ᵐ y ∂G.law i, y = 0 ∨ a ≤ y) (ha : 0 < a)
    (hS : (S : Set ℕ) ⊆ G.active) (hnS : i ∉ S) (ht : t ∈ Ioc (0:ℝ) 1) :
    continuation G (insert i S) t - continuation G S t ≤
      mean G i - success G i*min a (continuation G S t)/2 := by
  have hr := regular_subset h S ht
  have hv : 0 < continuation G S t := by
    have hw := wait_le_V hr.1
    rw [hr.2.1,add_zero] at hw
    exact hr.2.2.1.trans_le hw
  let θ := min a (continuation G S t) / continuation G S t
  have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg (le_min ha.le hv.le) hv.le,
    (div_le_one hv).mpr (min_le_right _ _)⟩
  have he : θ*continuation G S t = min a (continuation G S t) := div_mul_cancel₀ _ hv.ne'
  have hh := chord_gain h hν hj hi hl hS hnS ht hθ (he.le.trans (min_le_left _ _))
  rw [← he]
  linarith only [hh]

end Sharp.Prices.Movement
