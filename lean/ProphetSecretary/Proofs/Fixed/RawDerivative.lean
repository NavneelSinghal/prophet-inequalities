module

public import ProphetSecretary.Proofs.Fixed.RawChord
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Derivative in fix.tex:949–951 for an arbitrary countable pending set.
The logarithmic derivatives are bounded by the summable odds. Integrating
any finite subsum therefore gives an upper bound by the endpoint difference. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Raw
open PS

variable {E : Normal} {S : Set ℕ} {s z : ℝ}

private def fraction (E : Normal) (i : ℕ) (z : ℝ) :=
  E.odds i / (1+E.odds i*z)

private def slope (E : Normal) (S : Set ℕ) (s z : ℝ) :=
  E.generating S s z * (s*E.γ + ∑' i : S, fraction E i z)

private theorem odds_ge (h : E.valid) (hS : S ⊆ E.ordinary.active) (i : S) :
    0 ≤ E.odds i := First.odds_nonneg (Cutoff.labels h _ (hS i.property)).1

private theorem series (h : E.valid) (hS : S ⊆ E.ordinary.active) :
    Summable fun i : S => E.odds i :=
  First.odds_sum (Cutoff.unit h) (fun _ hi => (hS hi).1) (fun i hi => Cutoff.labels h i (hS hi))

private theorem factor_pos (h : E.valid) (hS : S ⊆ E.ordinary.active) (hz : 0 ≤ z)
    (i : S) : 0 < 1+E.odds i*z :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (odds_ge h hS i) hz)

private theorem fraction_bound (h : E.valid) (hS : S ⊆ E.ordinary.active) (hz : 0 ≤ z)
    (i : S) : fraction E i z ∈ Icc 0 (E.odds i) :=
  ⟨div_nonneg (odds_ge h hS i) (factor_pos h hS hz i).le,
    div_le_self (odds_ge h hS i) (le_add_of_nonneg_right (mul_nonneg (odds_ge h hS i) hz))⟩

private theorem log_eq (h : E.valid) (hS : S ⊆ E.ordinary.active) (s : ℝ) (hz : 0 ≤ z) :
    E.generating S s z = exp (s*E.γ*z + ∑' i : S, log (1+E.odds i*z)) := by
  rw [exp_add,rexp_tsum_eq_tprod (factor_pos h hS hz)
    (summable_log_one_add_of_summable ((series h hS).mul_right z))]
  rfl

private theorem gen_cont (h : E.valid) (hS : S ⊆ E.ordinary.active) (s : ℝ) :
    ContinuousOn (E.generating S s) (Icc 0 1) := by
  have hc : ContinuousOn (fun z => ∑' i : S, log (1+E.odds i*z)) (Icc 0 1) := by
    refine continuousOn_tsum (f := fun i : S => fun z => log (1+E.odds i*z))
      (fun i => (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.log
        (fun _ hz => (factor_pos h hS hz.1 i).ne')) (series h hS) ?_
    intro i z hz
    rw [norm_of_nonneg (log_nonneg (le_add_of_nonneg_right (mul_nonneg (odds_ge h hS i) hz.1)))]
    refine (log_le_sub_one_of_pos (factor_pos h hS hz.1 i)).trans ?_
    linarith only [mul_le_of_le_one_right (odds_ge h hS i) hz.2]
  exact (Real.continuous_exp.comp_continuousOn
    (((continuous_const (y := s*E.γ)).mul continuous_id).continuousOn.add hc)).congr
    (fun _ hz => log_eq h hS s hz.1)

private theorem gen_deriv (h : E.valid) (hS : S ⊆ E.ordinary.active) (s : ℝ) (hz : z ∈ Ioo 0 1) :
    HasDerivAt (E.generating S s) (slope E S s z) z := by
  have ht := hasDerivAt_tsum_of_isPreconnected
    (g := fun i : S => fun x => log (1+E.odds i*x)) (g' := fun i : S => fraction E i)
    (series h hS) isOpen_Ioo isPreconnected_Ioo
    (fun i x hx => by
      simpa only [fraction,mul_one] using (((hasDerivAt_id' x).const_mul
        (E.odds i)).const_add 1).log (factor_pos h hS hx.1.le i).ne')
    (fun i _ hx => by
      rw [norm_of_nonneg (fraction_bound h hS hx.1.le i).1]
      exact (fraction_bound h hS hx.1.le i).2) hz
    (summable_log_one_add_of_summable ((series h hS).mul_right z)) hz
  have he := (((hasDerivAt_id' z).const_mul (s*E.γ)).add ht).exp
  simp only [mul_one,Pi.add_apply,← log_eq h hS s hz.1.le] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hz.1] with x hx
  exact log_eq h hS s hx.le

theorem derivative_integral (h : E.valid) (hS : S ⊆ E.ordinary.active)
    (hs : s ∈ Ioc 0 1) (F : Finset S) :
    s*E.γ * (∫ z in (0:ℝ)..1, E.generating S s z) +
      (∑ i ∈ F, E.odds i * (∫ z in (0:ℝ)..1, E.generating (S \ {i.val}) s z)) ≤
      E.generating S s 1 - 1 := by
  have hA : S ⊆ E.G.active := fun _ hi => (hS hi).1
  have hl := fun i hi => Cutoff.labels h i (hS hi)
  have hi := ((gen_cont h hS s).integrableOn_Icc (μ := volume)).const_mul (s*E.γ)
  have hj (i : S) (_ : i ∈ F) : IntegrableOn
      (fun z => E.odds i * E.generating (S \ {i.val}) s z) (Icc (0:ℝ) 1) :=
    ((gen_cont h (sdiff_subset (t := {i.val}) |>.trans hS) s).integrableOn_Icc).const_mul _
  have hx := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := slope E S s)
    zero_le_one (gen_cont h hS s) (fun _ hz => (gen_deriv h hS s hz).hasDerivWithinAt)
    (hi.add (integrable_finsetSum F hj))
  simp only [Pi.add_def] at hx
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioc_ae_eq_Icc,integral_add hi (integrable_finsetSum F hj),
    integral_finsetSum F hj,integral_const_mul,
    show E.generating S s 0 = 1 from by simp [Normal.generating]] at hx
  simp_rw [integral_const_mul] at hx
  simp_rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set Ioc_ae_eq_Icc]
  apply hx
  intro z hz
  have hn := fraction_bound h hS hz.1.le
  have hm := Summable.of_nonneg_of_le (fun i => (hn i).1) (fun i => (hn i).2) (series h hS)
  have hp := (First.generating_bounds (Cutoff.unit h) hA hs hl (Ioo_subset_Icc_self hz)).1
  have ha := mul_le_mul_of_nonneg_left (hm.sum_le_tsum F (fun i _ => (hn i).1))
    (zero_le_one.trans hp)
  rw [slope,mul_add,mul_comm (s*E.γ)]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) ha)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [First.generating_omit (Cutoff.unit h) hA hl (Ioo_subset_Icc_self hz) i.property,
    fraction,mul_comm (1+_),mul_assoc,mul_div_cancel₀ _ (factor_pos h hS hz.1.le i).ne',mul_comm]

end Sharp.Fixed.Raw
