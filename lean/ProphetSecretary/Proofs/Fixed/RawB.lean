module

public import ProphetSecretary.Proofs.Fixed.RawDerivative
public import ProphetSecretary.Proofs.Fixed.RawExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two excess estimates of fix:Bcap, fix.tex:942–959. The second
term is expressed using the actual log moment. The assumption on the
raw cutoff is needed only for replacing that moment by d/u - 1. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed
open PS Prices.Area

variable {E : Normal} {S : Set ℕ} {s : ℝ} {i : ℕ}

private theorem label_cap (h : E.valid) (hi : i ∈ E.ordinary.active) :
    E.odds i * (E.mean i-E.d) ≤ (E.G.V-E.d) * E.odds i := by
  by_cases hp : E.pᵢ i = 0
  · simp [Normal.odds,hp]
  have hp' : 0 < E.pᵢ i := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  obtain ⟨ho,hu⟩ := (bound h).2.2.1 i hi.1
  let := ho.1
  have hm : E.mean i ≤ E.G.V := by
    have hh : (∫ y, y ∂E.G.law i) ≤
        ∫ y, (Ioi (0:ℝ)).indicator (fun _ => E.G.V) y ∂E.G.law i := by
      refine integral_mono_ae ho.2.2 ((integrable_const _).indicator measurableSet_Ioi) ?_
      filter_upwards [hu] with y hy
      by_cases hy₀ : 0 < y
      · rw [indicator_of_mem hy₀]
        exact hy
      · rw [indicator_of_notMem hy₀]
        exact le_of_not_gt hy₀
    rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact (div_le_iff₀ hp').mpr hh
  rw [mul_comm (E.G.V-E.d)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hm le_rfl)
    (First.odds_nonneg (Cutoff.labels h _ hi).1)

private theorem stream_cap (h : E.valid) :
    (∫ y, y-E.d ∂E.G.ν) ≤ (E.G.V-E.d)*E.γ := by
  have : IsFiniteMeasure E.G.ν := ⟨(First.stream_pos (Cutoff.unit h)).1⟩
  have hb := (bound h).2.2.2.1
  have hi : Integrable (fun y : ℝ => y) E.G.ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable E.G.V ?_
    exact hb.mono fun y hy => (norm_of_nonneg hy.1).le.trans hy.2
  have hu := integral_mono_ae (hi.sub (integrable_const E.d)) (integrable_const (E.G.V-E.d))
    (hb.mono fun _ hy => sub_le_sub hy.2 le_rfl)
  rw [integral_const,smul_eq_mul,mul_comm] at hu
  exact hu

theorem first_excess (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Ioc (0:ℝ) 1) :
    (∫ y, y-E.d ∂E.G.ν)*s*(∫ z in (0:ℝ)..1, E.generating S s z) +
      (∑' i : S, E.odds i*(E.mean i-E.d)*(∫ z in (0:ℝ)..1,
        E.generating (S \ {i.val}) s z)) ≤ odds E.rate * (E.G.V-E.d) := by
  have hv : E.a ≤ E.G.V := (mul_le_mul_iff_right₀ (sub_pos.mpr (q_range h).2)).mp
    ((Mo_bounds h).1.trans (Mo_bounds h).2)
  have hn := sub_nonneg.mpr ((d_lt h).le.trans hv)
  have hi (T : Set ℕ) (ht : T ⊆ S) : 0 ≤ ∫ z in (0:ℝ)..1, E.generating T s z :=
    First.generating_integral_nonneg (Cutoff.unit h) (fun _ hx => (hS (ht hx)).1) hs
      (fun j hj => Cutoff.labels h j (hS (ht hj)))
  have ht := First.B_sum (Cutoff.unit h) (S := S) (fun _ hx => (hS hx).1) hs
    (d_pos h).le (fun j hj => Cutoff.labels h j (hS hj))
  refine le_of_tendsto (ht.hasSum.const_add _) (.of_forall fun A => ?_)
  rw [mul_comm (odds E.rate)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Raw.derivative_integral h hS hs A).trans
    (sub_le_sub (raw_generating h hS hs) le_rfl)) hn)
  rw [mul_add,Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (stream_cap h) hs.1.le) (hi S Subset.rfl)).trans_eq ?_
    ring
  · exact (mul_le_mul_of_nonneg_right (label_cap h (hS i.property))
      (hi _ sdiff_subset)).trans_eq (mul_assoc _ _ _)

theorem Bcap (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Ioc (0:ℝ) 1) :
    E.B S s ≤ s*(1+odds E.rate/2) +
      min (odds E.rate * (E.G.V-E.d)) (exp E.rate*(E.KO - E.d*E.rate)) := by
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left
    (raw_chord h hS hs) hs.1.le) (le_min (first_excess h hS hs) (second_excess h hS hs)))
  rw [Normal.B,add_mul,one_mul,add_mul,add_assoc]

end Sharp.Fixed
