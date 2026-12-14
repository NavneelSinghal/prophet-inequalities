module

public import ProphetSecretary.Proofs.Fixed.RankCap
public import ProphetSecretary.Proofs.Fixed.LossAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The correction at a single mark (fix.tex 1337–1359). When the
threshold exceeds this mark, all prior qualifying observations had
to exceed it too. We first multiply the per-label survival bounds,
then integrate over the distinguished clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Rank
open Loss
attribute [local instance] uniform_prob
variable {F : Reduction} {ρ z y t : ℝ}

private theorem threshold_anti (hp : Shape F) (z : ℝ) :
    AntitoneOn (F.plan.W z) unit := by
  intro t ht r hr htr
  have hs := sub_le_sub_left htr 1
  have hu := hp.mono (one_sub_mem hr) (one_sub_mem ht) hs
  have hv := hp.spent (one_sub_mem hr) (one_sub_mem ht) hs
  unfold Schedule.W
  split
  next hh => rwa [ite_eq_left (htr.trans_lt hh)]
  split
  · exact (hp.order _ (one_sub_mem hr)).trans hu
  · exact hv

private theorem factor (h : F.base) (hp : Shape F) (hy : 0 ≤ y) (ht : t ∈ unit)
    (hw : y < F.plan.W z t) {i : ℕ} (hi : i ∈ F.labels) :
    exp (-t*F.logTail i (F.d+F.G*y)) ≤ 1 - F.qualifies i z t := by
  have := Loss.prob h hi
  let a := F.d + F.G*y
  let p := F.tail i a
  have h₀ : 0 ≤ a := add_nonneg (d_pos h).le (mul_nonneg (scale_pos h).le hy)
  have hp₁ : p < 1 := (tail_mem h hi h₀).2.trans_lt (success_mem h hi).2
  have he : F.qualifies i z t ≤ t*p := by
    rw [Reduction.qualifies,intervalIntegral.integral_of_le ht.1]
    have hh : (∫ u in Ioc (0:ℝ) t, p) = t*p := by
      rw [setIntegral_const,smul_eq_mul,volume_real_Ioc,sub_zero,max_eq_left ht.1]
    rw [← hh]
    apply integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg) (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have H := (threshold_anti hp z) ⟨hu.1.le,hu.2.trans ht.2⟩ ht hu.2
    exact measureReal_mono (Ioi_subset_Ioi
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw.le.trans H) (scale_pos h).le)))
  have hh := convexOn_exp.2 (mem_univ (log (1-p))) (mem_univ (0:ℝ))
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,exp_log (sub_pos.mpr hp₁),
    exp_zero,mul_zero,add_zero] at hh
  rw [Reduction.logTail,neg_mul_neg]
  exact hh.trans (by change t*(1-p)+(1-t)*1 ≤ _; linarith)

theorem survive_mark (h : F.base) (hp : Shape F) (hy : 0 ≤ y) (ht : t ∈ unit)
    (hw : y < F.plan.W z t)
    (hρ : F.logTotal.real (Ioi (F.d+F.G*y)) ≤ ρ) :
    exp (-ρ*t) ≤ F.survive F.labels z t := by
  let := (show F.labels.Finite from h.2.2.1.subset fun _ hi => hi.1).fintype
  let a := F.d + F.G*y
  have h₀ : 0 ≤ a := add_nonneg (d_pos h).le (mul_nonneg (scale_pos h).le hy)
  have HH : -ρ*t ≤ -t * F.logTotal.real (Ioi a) := by
    rw [neg_mul,neg_mul,mul_comm t]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hρ ht.1)
  refine (exp_le_exp.mpr HH).trans ?_
  rw [Copy.total_tail h h₀,tsum_fintype,Finset.mul_sum,exp_sum,Reduction.survive,tprod_fintype]
  exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => factor h hp hy ht hw i.property

private theorem live_mark (h : F.base) (hp : F.linearPlan) (hy : 0 ≤ y)
    (ht : t ∈ unit) (hw : y < F.plan.W z t) :
    live F.plan (z,t) = 1 := by
  have hh : t ≤ F.plan.stop z := by
    unfold Schedule.stop
    split
    next hz =>
      by_contra! hlt
      rw [Schedule.W,ite_eq_right hlt.not_gt,hp.1] at hw
      rw [hp.1] at hz
      have hle : 1-t ≤ F.a := (show 1-t ≤ z by linarith).trans hz
      exact hw.not_ge (((Linear.v_sign (Gain.l_pos h)).mpr hle).trans hy)
    exact ht.2
  simp [live,ind,hh]


private theorem amount_int (h : F.base) (hp : F.linearPlan) (y : ℝ) :
    Integrable (fun a => pos (W F a-y)) timeLaw := by
  have hr := regular prices_continuous h (Or.inl hp)
  have hs := affine_shape h hp
  refine Integrable.of_bound
    (((W_meas hr).sub measurable_const).max measurable_const).aestronglyMeasurable
    (pos (F.plan.U 1-y)) ?_
  have htime : ∀ᵐ a ∂timeLaw, a.2 ∈ unit := Measure.quasiMeasurePreserving_snd.ae uniform_mem
  filter_upwards [htime] with a ha
  have hh : W F a ≤ F.plan.U 1 := by
    have hu := hs.mono (one_sub_mem ha) ⟨zero_le_one,le_rfl⟩ (one_sub_mem ha).2
    rw [W,ite_eq_left ha,Schedule.W]
    split
    · exact hu
    · exact (hs.order _ (one_sub_mem ha)).trans hu
  rw [Real.norm_of_nonneg (show 0 ≤ pos (W F a-y) from le_max_right _ _)]
  exact max_le_max (sub_le_sub hh le_rfl) le_rfl

private def lowerPart (F : Reduction) (ρ y : ℝ) (a : Pair) :=
  exp (-ρ*a.2) * pos (W F a-y)

private theorem lower_int (h : F.base) (hp : F.linearPlan) (hρ : 0 ≤ ρ) (y : ℝ) :
    Integrable (lowerPart F ρ y) timeLaw := by
  have htime : ∀ᵐ a ∂timeLaw, a.2 ∈ unit := Measure.quasiMeasurePreserving_snd.ae uniform_mem
  exact (amount_int h hp y).bdd_mul (c := 1)
    (measurable_const.mul measurable_snd).exp.aestronglyMeasurable
    (htime.mono fun a ha => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) ha.1))

private theorem lower_mean (h : F.base) (hp : F.linearPlan) (hρ : 0 ≤ ρ) (y : ℝ) :
    correction F.l F.a ρ y = ∫ a, lowerPart F ρ y a ∂timeLaw := by
  rw [integral_prod_symm _ (lower_int h hp hρ y),correction]
  rw [← hp.1, intervalIntegral.integral_of_le zero_le_one]
  change ∫ s, exp (-ρ*(1-s)) * (s * pos (F.plan.U s-y) + (1-s) * pos (F.plan.v s-y))
    ∂uniform = _
  rw [← flip_mean]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with t ht
  let A := pos (F.plan.U (1-t)-y)
  let B := pos (F.plan.v (1-t)-y)
  have he : (fun z => lowerPart F ρ y (z,t)) =
      (fun z => exp (-ρ*t) * (ind (z < 1-t)*(A-B)+B)) := by
    funext z
    have hh : t < 1-z ↔ z < 1-t := by constructor <;> intro hy <;> linarith
    simp only [lowerPart,W_eq ht,Schedule.W,hh,ind]
    split <;> simp [A,B]
  have hi : Integrable (fun z => ind (z < 1-t)) uniform := Integrable.of_bound
    (ind_meas measurableSet_Iio).aestronglyMeasurable 1 (.of_forall fun _ => ind_norm _)
  rw [he,integral_const_mul,integral_add (hi.mul_const _) (integrable_const _),
    integral_mul_const,chance (one_sub_mem ht),integral_const,probReal_univ,one_smul]
  unfold A B
  rw [sub_sub_cancel]
  ring

def realPart (F : Reduction) (y : ℝ) (a : Pair) :=
  live F.plan a * (survive F F.labels a * pos (W F a-y))

theorem real_int (h : F.base) (hp : F.linearPlan) (y : ℝ) :
    Integrable (realPart F y) timeLaw := by
  have hr := regular prices_continuous h (Or.inl hp)
  exact ((amount_int h hp y).bdd_mul (c := 1)
    (survive_meas h hr (Subset.refl _)).aestronglyMeasurable
    (.of_forall fun a => norm_le (survive_mem h hr (Subset.refl _) a))).bdd_mul (c := 1)
    (live_meas F.plan).aestronglyMeasurable (.of_forall fun a => ind_norm _)

theorem correction_le (h : F.base) (hp : F.linearPlan) {ρ y : ℝ}
    (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (ht : F.logTotal.real (Ioi (F.d+F.G*y)) ≤ ρ) :
    correction F.l F.a ρ y ≤ F.plan.average
      (fun z t => F.survive F.labels z t * pos (F.plan.W z t - y)) := by
  rw [lower_mean h hp hρ y,average_eq (real_int h hp y)
    (fun z t ht => by simp only [realPart,W_eq ht,survive_eq ht])]
  refine integral_mono_ae (lower_int h hp hρ y) (real_int h hp y) ?_
  have htime : ∀ᵐ a ∂timeLaw, a.2 ∈ unit := Measure.quasiMeasurePreserving_snd.ae uniform_mem
  filter_upwards [htime] with a ha
  rcases a with ⟨z,t⟩
  simp only [realPart,lowerPart,W_eq ha,survive_eq ha]
  rcases le_or_gt (F.plan.W z t) y with hh | hh
  · simp [pos,max_eq_right (sub_nonpos.mpr hh)]
  rw [live_mark h hp hy ha hh,one_mul]
  exact mul_le_mul_of_nonneg_right (survive_mark h (affine_shape h hp) hy ha hh ht)
    (le_max_right _ _)

end Sharp.Fixed.Rank
