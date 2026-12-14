module

public import ProphetSecretary.Proofs.Fixed.RankCap
public import ProphetSecretary.Proofs.Fixed.GainTilt
public import ProphetSecretary.Proofs.Fixed.LossAffine
public import ProphetSecretary.Proofs.Fixed.LossRanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The affine gain estimate of fix.tex:657–694. The log draw has
smaller mean by the two-rank comparison, applied to the difference
of the two draws. We decrease the coefficient of the square before
taking the tangent. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Rank
open Loss Gain
variable {F : Reduction} {i : ℕ} {A : ℝ}

theorem success_eq (h : F.base) (hi : i ∈ F.labels) :
    success (F.E.kᵢ i) = F.E.pᵢ i := by
  rw [success,Normal.kᵢ,neg_neg,Real.exp_log (sub_pos.mpr (success_mem h hi).2),sub_sub_cancel]

theorem draw_mean (h : F.base) (hi : i ∈ F.labels) :
    (∫ x, x ∂F.draw i) = F.e i / F.G := by
  have hp := (success_mem h hi).1
  have ho := (h.1.1.1.choose_spec.2.2.1 i hi.1).1
  have := ho.1
  have he : (∫ x, x ∂F.E.G.law i) = ∫ x in Ioi 0, x ∂F.E.G.law i := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ho.2.1.mono fun x hx => ?_)
    rcases hx.eq_or_lt with hn|hn
    · simp [← hn]
    · rw [indicator_of_mem (show x ∈ Ioi 0 from hn)]
  have h0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  rw [Reduction.draw,integral_map (normalizeMark_meas F).aemeasurable
    (measurable_id'.aestronglyMeasurable),normalize,Measure.restrict_apply_univ,ite_eq_right h0,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
  unfold Reduction.normalizeMark
  rw [integral_div,integral_sub (f := fun x => x) ho.2.2.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,Reduction.e,Normal.mean,he]
  change (F.E.pᵢ i)⁻¹ * (((∫ x in Ioi 0, x ∂F.E.G.law i) - F.E.pᵢ i * F.d) / F.G) = _
  field_simp

theorem logDraw_int (h : F.base) (hi : i ∈ F.labels) (hc : F.bounded (F.G*A)) :
    Integrable id (F.logDraw i) := by
  have := logDraw_prob h hi
  refine Integrable.of_bound measurable_id.aestronglyMeasurable A ?_
  filter_upwards [logDraw_bounded h hi hc] with x hx
  simpa only [id_eq,Real.norm_of_nonneg hx.1.le] using hx.2

theorem logDraw_mean_le (h : F.base) (hi : i ∈ F.labels) (hc : F.bounded (F.G*A)) :
    (∫ x, x ∂F.logDraw i) ≤ F.e i / F.G := by
  have := draw_prob h hi
  have := logDraw_prob h hi
  have hx : Integrable id (F.draw i) := by
    have := Loss.prob h hi
    have ho := (h.1.1.1.choose_spec.2.2.1 i hi.1).1
    have hp := (success_mem h hi).1
    have h0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
    rw [Reduction.draw,integrable_map_measure measurable_id.aestronglyMeasurable
      (normalizeMark_meas F).aemeasurable,normalize,Measure.restrict_apply_univ,ite_eq_right h0]
    exact (((ho.2.2.integrableOn (s := Ioi 0)).sub (integrable_const F.d)).div_const _).smul_measure
      (ENNReal.inv_ne_top.mpr h0)
  have hy := logDraw_int h hi hc
  have hh := by_ranks h hi hc (D := fun p => p.2-p.1)
    ((hy.comp_snd _).sub (hx.comp_fst _)) (fun _ _ _ _ hle => ⟨sub_nonpos.mpr hle,by simp⟩)
  change Integrable (fun x => x) _ at hx hy
  rw [draws,integral_sub (hy.comp_snd _) (hx.comp_fst _),integral_fun_snd (fun x => x),
    integral_fun_fst (fun x => x),
    probReal_univ,probReal_univ,one_smul,one_smul] at hh
  rw [← draw_mean h hi]
  exact sub_nonpos.mp hh

theorem line_int {μ : Law} [IsProbabilityMeasure μ] (hi : Integrable id μ)
    (t : Tangent) (l a H G k : ℝ) (b : Bool) :
    Integrable (t.line l a H G k b) μ :=
  ((hi.const_mul _).add (integrable_const _)).const_mul _

theorem line_mean {μ : Law} [IsProbabilityMeasure μ] (hi : Integrable id μ)
    (t : Tangent) (l a H G k : ℝ) (b : Bool) :
    (∫ x, t.line l a H G k b x ∂μ) = t.line l a H G k b (∫ x, x ∂μ) := by
  simp only [Tangent.line]
  change Integrable (fun x => x) _ at hi
  rw [integral_const_mul,integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]

theorem tangent_int (h : F.base) (hc : F.bounded (H F)) (t : ℕ → Tangent) (hi : i ∈ F.labels) :
    Integrable (tangent F t i) (F.logDraw i) := by
  have := logDraw_prob h hi
  exact line_int (logDraw_int h hi (bounded h hc)) _ _ _ _ _ _ _


theorem z_range (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (hi : i ∈ F.labels) :
    F.z i ∈ Icc (F.a/(1+(1-F.a)*F.E.odds i)) F.a := by
  have ha := a_mem h
  have hs := Ioo_subset_Icc_self ha
  have hm := mass_pos h hp hu hi hs
  have hp' := sub_pos.mpr (success_mem h hi).2
  rw [← tilt_at F]
  refine ⟨?_,(tilted_mem h hp hu hi hs).2⟩
  have hl : 0 ≤ ∫ x in F.a..1, preTail F i x :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => measureReal_nonneg
  have he : 1+(1-F.a)*F.E.odds i = (1-F.a*F.E.pᵢ i)/(1-F.E.pᵢ i) := by
    unfold Normal.odds
    field_simp
    ring
  have hd : mass F i F.a ≤ 1 - F.a*F.E.pᵢ i :=
    sub_le_sub (sub_le_self 1 hl) le_rfl
  rw [he,div_div_eq_mul_div,tilted]
  exact div_le_div_of_nonneg_left (mul_nonneg ha.1.le hp'.le) hm hd

private theorem min_var {x y z : ℝ} (hz : z ∈ Icc x y) :
    min (x*(1-x)) (y*(1-y)) ≤ z*(1-z) := by
  rcases le_total (z+x) 1 with h|h
  · apply min_le_of_left_le
    linarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr h)]
  · apply min_le_of_right_le
    have he := h.trans (add_le_add le_rfl (hz.1.trans hz.2))
    linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr he)]

theorem weight_bound (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (hi : i ∈ F.labels) {t : Tangent} (ht : t.valid F.l F.a (F.E.kᵢ i)) :
    F.E.pᵢ i * F.E.kᵢ i * t.weight ≤
      F.E.q * F.E.odds i ^ 2 / 2 * (F.z i * (1-F.z i)) := by
  have hq : exp (-F.l) = F.E.q := by
    rw [Reduction.l,Normal.rate,neg_neg,Real.exp_log (q_pos h)]
  have hs := (success_mem h hi).1
  have hk := rate_pos h hi
  have hh := ht.2.2
  simp only [astar,hq,odds_eq h hi,success_eq h hi] at hh
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hs.le hk.le)).trans ?_
  rw [← mul_assoc,show F.E.pᵢ i * F.E.kᵢ i * (F.E.q * F.E.odds i ^ 2 /
      (2*F.E.pᵢ i*F.E.kᵢ i)) = F.E.q * F.E.odds i ^ 2 / 2 by field_simp]
  exact mul_le_mul_of_nonneg_left (min_var (z_range h hp hu hi))
    (div_nonneg (mul_nonneg (q_pos h).le (sq_nonneg _)) (by norm_num))

private theorem quadratic (w b : ℝ) {L : ℝ} (hL : 0 < L) :
    2*w*b - w^2*L ≤ b^2/L := by
  rw [le_div_iff₀ hL]
  linarith only [sq_nonneg (b - w*L)]

theorem gain_of_tangents (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (hc : F.bounded (F.G*A)) (hv : Variation F A) (t : ℕ → Tangent) (b : Bool)
    (ht : ∀ i ∈ F.labels, (t i).valid F.l F.a (F.E.kᵢ i) ∧
      Monotone ((t i).line F.l F.a A F.G (F.E.kᵢ i) b))
    (hl : ∀ i ∈ F.labels, F.G * (t i).line F.l F.a A F.G (F.E.kᵢ i) b (F.e i / F.G) ≤
      (t i).weight * (2*(t i).w*(F.Δ i / F.E.odds i) - (t i).w^2*F.Lavg A)) :
    (∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i *
      ∫ y, (t i).line F.l F.a A F.G (F.E.kᵢ i) b y ∂F.logDraw i) ≤ F.gain / F.G := by
  let := (finite h).fintype
  have hG := scale_pos h
  rw [le_div_iff₀ hG,tsum_fintype,Finset.sum_mul]
  apply le_trans _ hv.2.1
  rw [tsum_fintype,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := i.property
  have := logDraw_prob h hi
  have ho := odds_pos h hi
  have hp' := mul_nonneg (success_mem h hi).1.le (rate_pos h hi).le
  have hw := (ht i hi).1
  have hm := (ht i hi).2 (logDraw_mean_le h hi hc)
  have hL := hv.1
  rw [line_mean (logDraw_int h hi hc),mul_assoc,mul_comm _ F.G]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm hG.le).trans
    ((hl i hi).trans (mul_le_mul_of_nonneg_left (quadratic _ _ hL) hw.2.1))) hp').trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (weight_bound h hp hu hi hw)
    (div_nonneg (sq_nonneg _) hL.le)).trans_eq ?_
  field_simp


theorem sigma_nonneg (h : F.base) (hi : i ∈ F.labels) :
    0 ≤ σ F.a (F.E.kᵢ i) := by
  rw [σ,odds_eq h hi]
  have ho := (odds_pos h hi).le
  have ha := a_mem h
  exact mul_nonneg ho (le_min (div_nonneg zero_le_one (sub_nonneg.mpr ha.2.le))
    (add_nonneg (div_nonneg zero_le_one ha.1.le) ho))

theorem Lavg_single (h : F.base) (hc : F.bounded A) (hi : i ∈ F.labels) :
    F.Lavg A ≤ Lstar F.l F.a A - σ F.a (F.E.kᵢ i)*(A-F.e i) := by
  rw [Reduction.Lavg,finite_sum (finite h) (fun j => σ F.a (F.E.kᵢ j)*(A-F.e j))]
  exact sub_le_sub_left (Finset.single_le_sum (fun j hj =>
    mul_nonneg (sigma_nonneg h ((finite h).mem_toFinset.mp hj))
      (sub_nonneg.mpr (mean_bounds h hc j ((finite h).mem_toFinset.mp hj)).2))
    ((finite h).mem_toFinset.mpr hi)) _

theorem gain_le (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F))
    (hv : Variation F (H F)) (t : ℕ → Tangent)
    (ht : ∀ i ∈ F.labels, (t i).valid F.l F.a (F.E.kᵢ i) ∧ Monotone (tangent F t i)) :
    (∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i * ∫ y, tangent F t i y ∂F.logDraw i) ≤
      F.gain / F.G := by
  refine gain_of_tangents h (Or.inl hp) (affine_shape h hp).mono (bounded h hc) hv
    t false ht ?_
  intro i hi
  have hG := scale_pos h
  have hw := (ht i hi).1
  have hb : F.e i + F.a/2 ≤ F.Δ i / F.E.odds i :=
    (le_div_iff₀ (odds_pos h hi)).mpr (by rw [mul_comm]; exact hv.2.2 i hi)
  have hl := Lavg_single h hc hi
  have he : F.G * (t i).line F.l F.a (H F) F.G (F.E.kᵢ i) false (F.e i / F.G) =
      (t i).weight * (2*(t i).w*(F.e i + F.a/2) -
        (t i).w^2*(Lstar F.l F.a (H F) - σ F.a (F.E.kᵢ i)*(H F-F.e i))) := by
    have hh := div_nonneg (sq_nonneg (t i).w) (a_mem h).1.le
    simp [Tangent.line,min_eq_left hh]
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hw.1))
    (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) hw.2.1

end Sharp.Fixed.Rank

