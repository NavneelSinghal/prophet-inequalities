module

public import ProphetSecretary.Proofs.Prices.ConditionalChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The surplus bound from thinning, ran.tex:897–913. After subtracting
the original surplus one may bound the normalized tail integral on
[w,1] from below by its value at w. This has the same limit as w → 1. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Sharp.Prices.Conditional
open PS.Flow

variable {S : State} {P : Plan} {u w : ℝ}

theorem avg_int {f : State → ℝ → ℝ} (hf : ∀ A ⊆ S, IntervalIntegrable (f A) volume 0 1) :
    IntervalIntegrable (average S f) volume 0 1 := by
  have hh := IntervalIntegrable.sum S.powerset (μ := volume) (a := 0) (b := 1)
    (f := fun A u => weight S A u * f A u)
    (fun A hA => (hf _ (Finset.mem_powerset.mp hA)).continuousOn_mul
      (by unfold weight; fun_prop))
  convert hh using 1
  funext u
  simp only [PS.Flow.average, Finset.sum_apply]

namespace Plan

theorem eligible_int (h : P.Good S) : IntervalIntegrable (P.eligible S) volume 0 1 := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun _ hu _ _ huv => eligible_anti h le_rfl hu.1 huv

theorem surplus_int (h : P.Good S) : IntervalIntegrable (P.surplus S) volume 0 1 := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun _ hu _ _ huv => max_le_max (sub_le_sub_left (B_mono h le_rfl hu.1 huv) _) le_rfl

theorem accept_int (h : P.Good S) : IntervalIntegrable (P.accept S) volume 0 1 :=
  (eligible_int h).mul_continuousOn (Continuous.continuousOn
    ((P.gen_cont S).comp (continuous_id.prodMk continuous_const)))

def tail (P : Plan) (w : ℝ) (S : State) (u : ℝ) := P.eligible S u * P.b S u w

theorem tail_int (h : P.Good S) (w : ℝ) :
    IntervalIntegrable (average S (P.tail w)) volume 0 1 :=
  avg_int fun A hA => (eligible_int (h.sub hA)).mul_continuousOn ((P.b_u A w).continuousOn)

theorem A_int (h : P.Good S) :
    IntervalIntegrable (average S P.surplus) volume 0 1 :=
  avg_int fun _ hA => surplus_int (h.sub hA)

theorem R_int (h : P.Good S) :
    IntervalIntegrable (average S P.accept) volume 0 1 :=
  avg_int fun _ hA => accept_int (h.sub hA)

theorem A_nonneg (hu : u ∈ Icc 0 1) (P : Plan) (S : State) :
    0 ≤ average S P.surplus u :=
  (avg_const S u 0).ge.trans (avg_mono hu fun _ _ => le_max_right _ _)

theorem tail_nonneg (h : P.Good S) (hu : u ∈ Icc 0 1) (hw : 0 ≤ w) :
    0 ≤ average S (P.tail w) u := by
  refine (avg_const S u 0).ge.trans (avg_mono hu (g := fun A => P.tail w A u) ?_)
  intro A hA
  exact mul_nonneg (by unfold eligible ind; split <;> simp) (b_nonneg (h.sub hA) hu.1 hw)

private theorem local_thin (h : P.Good S) (hu : u ∈ Icc 0 1) (hw : w ∈ Ioo 0 1) :
    P.surplus S u + (1-w)*P.tail w S u ≤ avg S w (fun A => P.surplus A (w*u)) := by
  by_cases he : P.B S u < P.a
  · have hh : (1-w)*P.b S u w ≤ ∫ z in w..1, P.b S u z := by
      have h' := intervalIntegral.integral_mono_on hw.2.le
        (intervalIntegrable_const (c := P.b S u w))
        ((P.b_z _ _).intervalIntegrable (μ := volume) _ _)
        (fun z hz => b_mono h le_rfl hu.1 le_rfl hw.1.le hz.1)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h'
    refine le_trans ?_ (avg_mono (Ioo_subset_Icc_self hw)
      (f := fun A => P.a - P.B A (w*u)) (fun _ _ => le_max_left _ _))
    rw [avg_sub, avg_const, P.B_thin S u hw.1, tail, eligible,
      show ind (P.B S u < P.a) = 1 by simp [ind,he],one_mul,surplus,pos,
      max_eq_left (sub_nonneg.mpr he.le), B,← intervalIntegral.integral_add_adjacent_intervals
        ((P.b_z S u).intervalIntegrable 0 w) ((P.b_z S u).intervalIntegrable w 1)]
    linarith only [hh]
  · have hz : P.surplus S u + (1-w)*P.tail w S u = 0 := by
      simp [surplus,pos,max_eq_right (sub_nonpos.mpr (not_lt.mp he)),tail,eligible,ind,he]
    rw [hz]
    exact (avg_const S w 0).ge.trans (avg_mono (Ioo_subset_Icc_self hw)
      fun _ _ => le_max_right _ _)

theorem thin_surplus (h : P.Good S) (hu : u ∈ Icc 0 1) (hw : w ∈ Ioo 0 1) :
    average S P.surplus u + (1-w)*average S (P.tail w) u ≤ average S P.surplus (w*u) := by
  change avg S u (fun A => P.surplus A u) + (1-w)*avg S u (fun A => P.tail w A u) ≤
    avg S (w*u) (fun A => P.surplus A (w*u))
  rw [← thin S u w,← avg_mul,← avg_add]
  exact avg_mono hu fun _ hA => local_thin (h.sub hA) hu hw

theorem thin_integral (h : P.Good S) (hw : w ∈ Ioo 0 1) :
    w*(∫ u in (0:ℝ)..1, average S (P.tail w) u) ≤
      ∫ u in (0:ℝ)..1, average S P.surplus u := by
  have hA := A_int h
  have hsub : uIcc (0:ℝ) w ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hw.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hw.2.le
  have hcomp := (hA.mono_set hsub).comp_mul_left (c := w)
  rw [zero_div,div_self hw.1.ne'] at hcomp
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (hA.add ((tail_int h w).const_mul (1-w))) hcomp (fun _ hu => thin_surplus h hu hw)
  rw [intervalIntegral.integral_add hA ((tail_int h w).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hw.1.ne',
    mul_zero,mul_one,smul_eq_mul] at hh
  have ht := intervalIntegral.integral_mono_interval (le_refl 0) hw.1.le hw.2.le
    (show 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] average S P.surplus by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact A_nonneg (Ioc_subset_Icc_self hu) _ _) hA
  have hb := mul_le_mul_of_nonneg_left hh hw.1.le
  rw [mul_inv_cancel_left₀ hw.1.ne'] at hb
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hw.2)
  linarith only [hb,ht]

theorem tail_limit (h : P.Good S) :
    (∫ u in (0:ℝ)..1, average S (P.tail 1) u) ≤
      ∫ u in (0:ℝ)..1, average S P.surplus u := by
  have hh : Tendsto (fun w => ∫ u in (0:ℝ)..1, average S (P.tail w) u)
      (𝓝[<] 1) (𝓝 (∫ u in (0:ℝ)..1, average S (P.tail 1) u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (average S (P.tail 1)) ?_ ?_ (tail_int h 1) ?_
    · rw [uIoc_of_le zero_le_one]
      exact .of_forall fun w => (tail_int h w).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
      filter_upwards with u
      rw [uIoc_of_le zero_le_one]
      intro hu
      have hu' := Ioc_subset_Icc_self hu
      rw [Real.norm_of_nonneg (tail_nonneg h hu' hw.1.le)]
      refine avg_mono hu' (f := fun A => P.tail w A u) (g := fun A => P.tail 1 A u)
        (fun A hA => mul_le_mul_of_nonneg_left
          (b_mono (h.sub hA) le_rfl hu'.1 le_rfl hw.1.le hw.2.le) ?_)
      unfold eligible ind
      split <;> simp
    · filter_upwards with u
      intro _
      have hc : Continuous (fun w => average S (P.tail w) u) := by
        unfold PS.Flow.average tail
        exact continuous_finsetSum _ fun A _ =>
          continuous_const.mul (continuous_const.mul (P.b_z A u))
      exact hc.continuousWithinAt
  have hh' := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ))).mul hh
  rw [one_mul] at hh'
  apply le_of_tendsto hh'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
  exact thin_integral h hw

end Plan
end Sharp.Prices.Conditional
