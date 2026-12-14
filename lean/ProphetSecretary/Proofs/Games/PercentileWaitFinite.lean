module

public import ProphetSecretary.Proofs.Games.FlowAverage
public import ProphetSecretary.Proofs.Games.FlowRight
public import ProphetSecretary.Proofs.Games.FlowEquation
public import ProphetSecretary.Proofs.Games.FlowDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! The waiting inequality of lift.tex:336. For finite pending sets,
the derivative of the weights in the average accounts for label arrivals.
After removing those terms the continuation earns at least one per unit
time, which makes the normalized expected shortfall decrease. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game Flow

variable {G : Game} {B x s t u : ℝ} {S A : State}

def shortfall (G : Game) (x : ℝ) (S : State) (t : ℝ) :=
  pos (x-continuation G S t)

private theorem income_floor (hJ : G.J = 1) (ht : 0 < t)
    (hx : continuation G S t ≤ x) :
    1 ≤ income G S t + drift (fun T => shortfall G x T t) S t := by
  have hn (μ : Law) (z : ℝ) : 0 ≤ gain μ z := integral_nonneg fun _ => le_max_right _ _
  rw [income,hJ,drift,add_assoc,add_assoc,← Finset.sum_add_distrib]
  refine le_add_of_nonneg_right (add_nonneg (hn _ _) (Finset.sum_nonneg ?_))
  intro i _
  rw [← add_div,shortfall,shortfall,pos,pos,max_eq_left (sub_nonneg.mpr hx)]
  refine div_nonneg ?_ ht.le
  linarith only [hn (G.law i) (continuation G (S.erase i) t),
    le_max_left (x-continuation G (S.erase i) t) 0]

private theorem derivative (h : regular G B) (hJ : G.J = 1)
    (hS : (S : Set ℕ) ⊆ G.active) (ht : t ∈ Ioo (0:ℝ) 1) (hx : t < x) :
    ∃ d, HasDerivWithinAt (shortfall G x S) d (Ici t) t ∧
      (d - drift (fun T => shortfall G x T t) S t)*(x-t) + shortfall G x S t ≤ 0 := by
  have hv := hasDerivAt_income h hS (first_equation _ _ h _ hS) ht
  obtain ⟨d,hd,he⟩ := pos_right (hv.const_sub x)
  refine ⟨d,hd,?_⟩
  rcases he with ⟨rfl,hz⟩|⟨rfl,hp⟩
  · have hs : shortfall G x S t = 0 := max_eq_right hz
    rw [hs,add_zero,zero_sub]
    refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (sub_nonneg.mpr hx.le)
    apply Finset.sum_nonneg
    intro i _
    simp only [hs,sub_zero]
    exact div_nonneg (le_max_right _ _) ht.1.le
  · have hw : t ≤ continuation G S t := by
      have hh := wait_le_V (bounded_subset h.1 (S:Set ℕ) (Ioo_subset_Icc_self ht))
      simpa only [Game.subset,hJ,h.2.1,mul_one,add_zero,continuation,v] using hh
    have hu := mul_le_mul_of_nonneg_right (income_floor hJ ht.1 (sub_nonneg.mp hp))
      (sub_nonneg.mpr hx.le)
    rw [show shortfall G x S t = x-continuation G S t from max_eq_left hp]
    linarith only [hu,hw]

private theorem average_derivative (h : regular G B) (hJ : G.J = 1)
    (hA : (A : Set ℕ) ⊆ G.active) (ht : t ∈ Ioo (0:ℝ) 1) (hx : t < x) :
    ∃ d, HasDerivWithinAt (fun z => average A (shortfall G x) z / (x-z)) d (Ici t) t ∧
      d ≤ 0 := by
  have hs (S : State) (hS : S ⊆ A) := derivative h hJ
    ((Finset.coe_subset.mpr hS).trans hA) ht hx
  choose! d hd hu using hs
  have ha := average_deriv ht hd
  refine ⟨_,ha.fun_div ((hasDerivWithinAt_id t (Ici t)).const_sub x)
    (sub_pos.mpr hx).ne',div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  simp only [mul_neg_one,sub_neg_eq_add,Flow.average,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun S hS => ?_
  rw [mul_assoc,← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.mpr ht.2.le) _))
    (hu S (Finset.mem_powerset.mp hS))

theorem average_wait (h : regular G B) (hJ : G.J = 1)
    (hA : (A : Set ℕ) ⊆ G.active) (hu : 0 < u) (hus : u < s) (hs : s ≤ 1) (hx : s < x) :
    average A (shortfall G x) s * (x-u) ≤ average A (shortfall G x) u * (x-s) := by
  let f (z : ℝ) := average A (shortfall G x) z / (x-z)
  have hc : ContinuousOn f (Icc u s) := by
    refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id)
      (fun z hz => (sub_pos.mpr (hz.2.trans_lt hx)).ne')
    apply continuousOn_finsetSum
    intro S _
    have hw : Continuous (weight A S) := by unfold weight; fun_prop
    have hv : ContinuousOn (continuation G S) (Icc u s) :=
      (Cut.continuous_v h.1 h.2.1 S).mono (Icc_subset_Icc hu.le hs)
    exact hw.continuousOn.mul ((continuousOn_const.sub hv).sup continuousOn_const)
  suffices f s ≤ f u from
    (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr (hus.trans hx))).mp this
  refine image_le_of_liminf_slope_right_le_deriv_boundary hc
    (B:=fun _ => f u) (B':=fun _ => 0) le_rfl continuousOn_const
    (fun z _ => (hasDerivAt_const z _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hus.le)
  intro z hz r hr
  obtain ⟨d,hd,hle⟩ := average_derivative h hJ hA ⟨hu.trans_le hz.1,hz.2.trans_le hs⟩
    (hz.2.trans hx)
  exact hd.liminf_right_slope_le (hle.trans_lt hr)

end Sharp.PS.Percentile
