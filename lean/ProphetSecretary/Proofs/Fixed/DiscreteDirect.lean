module

public import ProphetSecretary.Proofs.Fixed.DirectStatement
public import ProphetSecretary.Proofs.Trials
import Mathlib.Tactic.Linarith

/-! The finite direct case of fix.tex:1391–1418. The direct integral
certificate is an explicit hypothesis. Its margin is uniform over the
finite reductions, since the total log mass is at most 0.65. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Discrete
open Loss
variable {F : Reduction}

theorem direct_cap (h : F.base) (hd : 0.72*exp (-F.l) ≤ F.d)
    (hc : F.bounded (Hcap F.l F.d)) (hr : F.a ∈ Icc 0.1 0.9) :
    F.bounded (cap F.l F.a 0) := by
  have hl := Gain.l_pos h
  have ha := (by norm_num : (0:ℝ) < 0.1).trans_le hr.1
  have hu : 0 < u F.l F.a := div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hl ha))) hl
  have hd' : max (0.72*exp (-F.l)) (u F.l F.a/(1-F.l*0)) ≤ F.d := by
    refine max_le hd ?_
    rw [mul_zero,sub_zero,div_one,h.2.2.2.2.2.2.2.2.2.1]
    exact le_mul_of_one_le_left hu.le h.2.2.2.2.2.2.2.2.1
  have hh : Hcap F.l F.d ≤ cap F.l F.a 0 := by
    unfold cap Hcap
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 0.277)) _)
      (by unfold success; linarith only [exp_pos (-F.l)])
  exact fun i hi => (hc i hi).mono fun _ hy => hy.trans hh

theorem log_cap (h : F.base) {H : ℝ} (hc : F.bounded H) (hH : 0 ≤ H) :
    ∀ᵐ y ∂F.logTotal, y-F.d ≤ H := by
  have := Copy.total_finite h
  have hu : ∀ᵐ y ∂F.logTotal, y ≤ F.d + H := by
    rw [ae_iff]
    simp only [not_le]
    change F.logTotal (Ioi (F.d + H)) = 0
    rw [← measureReal_eq_zero_iff,Copy.total_tail h (add_nonneg (d_pos h).le hH)]
    refine (tsum_congr (g := fun _ : F.labels => (0:ℝ)) ?_).trans tsum_zero
    intro i
    have := Loss.prob h i.property
    have ht : F.tail i (F.d + H) = 0 := (measureReal_eq_zero_iff).mpr
      (measure_eq_zero_iff_ae_notMem.mpr ((hc i i.property).mono fun _ hy =>
        not_lt.mpr (by linarith only [hy])))
    simp [Reduction.logTail,ht]
  exact hu.mono fun _ hy => sub_le_iff_le_add'.mpr hy

theorem direct_scale (h : F.base) (hp : F.linearPlan) (hc : F.bounded (cap F.l F.a 0)) :
    F.G ∈ Icc 1 (1+F.l*cap F.l F.a 0) := by
  have := Copy.total_finite h
  have hi : Integrable (fun y => y-F.d) F.logTotal :=
    (Copy.Adjust.total_int h).sub (integrable_const _)
  have he := integral_mono_ae hi (integrable_const _) (log_cap h hc (Rank.cap_bound h hc).1)
  rw [integral_const,smul_eq_mul,Copy.total_mass h] at he
  exact ⟨h.2.2.2.2.2.2.2.2.1,hp.2.trans_le (add_le_add le_rfl he)⟩

theorem direct_margin (hdir : DirectCheck) (F : Reduction) (h : F.base) (hp : F.linearPlan)
    (hb : F.d < F.E.B F.labels 1) (hd : 0.72*exp (-F.l) ≤ F.d)
    (hc : F.bounded (Hcap F.l F.d)) (hr : F.a ∈ Icc 0.1 0.9) (ha : directRange F.l F.a) :
    C*F.E.G.P + 0.000001 < F.E.G.V := by
  have hcap := direct_cap h hd hc hr
  have hG := direct_scale h hp hcap
  obtain ⟨D,hD,_,ht,hdirect⟩ := hdir F.l F.a F.G ha hG
  have ht' (i : ℕ) (hi : i ∈ F.labels) : ∃ t, debit F.l F.a F.G (F.E.kᵢ i) D t := by
    refine ht _ ⟨rate_pos h hi,?_⟩
    rw [← Gain.rate_sum h]
    exact Finset.single_le_sum (fun j hj => (rate_pos h ((Gain.finite h).mem_toFinset.mp hj)).le)
      ((Gain.finite h).mem_toFinset.mpr hi)
  have hv := (lt_div_iff₀ (scale_pos h)).mp (hdirect.trans_le
    (Rank.by_rank PS.first_offer F h hp hb hcap D hD ht'))
  have hP : 0 ≤ F.E.G.P := add_nonneg
    (show 0 ≤ F.E.G.J from zero_le_one.trans_eq h.1.2.1.symm)
    (integral_nonneg (Game.M_nonneg _))
  linarith only [hv,hG.1,mul_le_mul_of_nonneg_right PS.restricted_stream.1.le hP]

theorem direct_case (hdir : DirectCheck) (F : Reduction) (h : F.base) (hp : F.linearPlan)
    (hb : F.d < F.E.B F.labels 1) (hd : 0.72*exp (-F.l) ≤ F.d)
    (hc : F.bounded (Hcap F.l F.d)) (hr : F.a ∈ Icc 0.1 0.9) (ha : directRange F.l F.a) :
    C*F.E.G.P + 0.000001 * (∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i) ≤ F.E.G.V := by
  refine le_trans (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) ?_))
    (direct_margin hdir F h hp hb hd hc hr ha).le
  rw [Gain.finite_sum (Gain.finite h) (fun i => F.E.pᵢ i * F.E.kᵢ i)]
  refine le_trans ?_ ((Gain.rate_sum h).trans_le (h.2.2.2.2.2.2.1.2.trans (by norm_num)))
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Gain.finite h).mem_toFinset.mp hi
  exact mul_le_of_le_one_left (rate_pos h hi').le (success_mem h hi').2.le

end Sharp.Fixed.Discrete
