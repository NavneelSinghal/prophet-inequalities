module

public import ProphetSecretary.Proofs.Games.Flow
public import ProphetSecretary.Proofs.Games.CutTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differentiating the first-arrival equation on the open time interval.
The factors from the exponential and the pending labels give, respectively,
the stream rate and the rate 1/t for each remaining label. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open Game

variable {G : Game} {B t : ℝ} {S : Finset ℕ}

theorem gain_cont (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    Continuous (gain μ) := by
  have hp (v : ℝ) : Integrable (fun x => pos (x-v)) μ :=
    (hi.sub (integrable_const v)).sup (integrable_const (0:ℝ))
  refine (LipschitzWith.of_dist_le_mul (K := (μ.real univ).toNNReal) ?_).continuous
  intro u v
  rw [coe_toNNReal _ measureReal_nonneg,dist_eq_norm,dist_eq_norm,gain,gain,
    ← integral_sub (hp u) (hp v),mul_comm]
  refine norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)
  rw [norm_eq_abs,norm_eq_abs]
  exact (abs_max_sub_max_le_abs (x-u) (x-v) 0).trans_eq
    (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

theorem contribution_cont (h : regular G B) {μ : Law} [IsFiniteMeasure μ]
    (hi : Integrable id μ) (S : Finset ℕ) :
    ContinuousOn (contribution G S μ) (Icc 0 1) := by
  have hv : ContinuousOn (continuation G S) (Icc 0 1) := Cut.continuous_v h.1 h.2.1 _
  have hp : Continuous (phase G) := by unfold phase; fun_prop
  exact (hp.continuousOn.mul (continuousOn_id.pow _)).mul
    (((gain_cont μ hi).comp_continuousOn hv).add
      (continuousOn_const.mul (hv.sub (continuousOn_const.mul continuousOn_id))))

private theorem integral_deriv (h : regular G B) {μ : Law} [IsFiniteMeasure μ]
    (hi : Integrable id μ) (S : Finset ℕ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ u in (0:ℝ)..s, contribution G S μ u)
      (contribution G S μ t) t := by
  have hc := contribution_cont h hi S
  refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable
    (hc.mono ?_)) (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hc.mono Ioo_subset_Icc_self) _ ht) (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  rw [uIcc_of_le ht.1.le]
  exact Icc_subset_Icc_right ht.2.le

private def weight (G : Game) (S : Finset ℕ) (s : ℝ) := phase G s * s^S.card

private def rate (G : Game) (S : Finset ℕ) (s : ℝ) :=
  weight G S s * G.ν.real univ + S.card * (phase G s * s^(S.card - 1))

private theorem weight_ne (G : Game) (S : Finset ℕ) (ht : 0 < t) : weight G S t ≠ 0 :=
  mul_ne_zero (exp_pos _).ne' (pow_ne_zero _ ht.ne')

private theorem weight_deriv (G : Game) (S : Finset ℕ) (t : ℝ) :
    HasDerivAt (weight G S) (rate G S t) t := by
  have hp := ((hasDerivAt_id' t).const_mul (G.ν.real univ)).exp
  refine (hp.fun_mul ((hasDerivAt_id' t).fun_pow S.card)).congr_deriv ?_
  unfold rate weight phase
  ring

private theorem balance (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (ht : 0 < t) :
    contribution G S G.ν t + (∑ i ∈ S, contribution G (S.erase i) (G.law i) t) =
      weight G S t * (income G S t - G.J) +
        rate G S t * (continuation G S t - G.J*t) := by
  let d (i : ℕ) := (gain (G.law i) (continuation G (S.erase i) t) +
    continuation G (S.erase i) t - continuation G S t) / t
  have he (i : ℕ) (hi : i ∈ S) :
      contribution G (S.erase i) (G.law i) t =
        weight G S t * d i +
          phase G t * t^(S.card - 1) * (continuation G S t - G.J*t) := by
    have := (h.1.2.2.1 i (hS hi)).1.1
    have hm : (G.law i).real univ = 1 := by simp [Measure.real]
    have hn := (Finset.card_pos.mpr ⟨i,hi⟩).ne'
    rw [contribution, Finset.card_erase_of_mem hi, hm, weight, ← pow_sub_one_mul hn t]
    unfold d
    field_simp
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, contribution, rate, income]
  unfold d weight
  ring

theorem hasDerivAt_income (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active)
    (heq : ∀ s ∈ Ioc (0:ℝ) 1, equation G S s) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (continuation G S) (income G S t) t := by
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have hi : Integrable id G.ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
    filter_upwards [h.2.2.2.2] with x hx
    simpa [abs_of_pos hx.1] using hx.2
  have hl (i : ℕ) (hi : i ∈ S) :
      HasDerivAt (fun s => ∫ u in (0:ℝ)..s, contribution G (S.erase i) (G.law i) u)
        (contribution G (S.erase i) (G.law i) t) t := by
    have ha := (h.1.2.2.1 i (hS hi)).1
    have := ha.1
    exact integral_deriv h ha.2.2 _ ht
  have hd := (integral_deriv h hi S ht).fun_add (HasDerivAt.fun_sum hl)
  rw [balance h hS ht.1] at hd
  have hw := weight_ne G S ht.1
  have hq := (hd.fun_div (weight_deriv G S t) hw).fun_add ((hasDerivAt_id' t).const_mul G.J)
  refine (hq.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs' := heq s ⟨hs.1,hs.2.le⟩
    unfold equation at hs'
    rw [← hs']
    change continuation G S s = weight G S s * _ / weight G S s + _
    rw [mul_div_cancel_left₀ _ (weight_ne G S hs.1),sub_add_cancel]
  · have he := heq t ⟨ht.1,ht.2.le⟩
    unfold equation at he
    rw [← he, ← show weight G S t = phase G t * t^S.card from rfl]
    field_simp
    ring

end Sharp.PS.Flow
