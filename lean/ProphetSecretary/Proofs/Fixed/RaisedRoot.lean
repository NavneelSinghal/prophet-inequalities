module

public import ProphetSecretary.Proofs.Fixed.Parameters
public import ProphetSecretary.Proofs.Fixed.LossAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuity of the reference mark in fix.tex 1088–1099. Work in
the pending duration r. The cost is strictly decreasing in r, so signs
at fixed durations on either side of the root persist for nearby cutoffs.
At the boundary r = a, the constraint r ≥ a gives the lower estimate. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology Classical
namespace Sharp.Fixed
namespace Param

variable {l a z r s : ℝ}

theorem pending_inverse (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hz : reference l a z) : (affine l a).U ((affine l a).r z) = z := by
  let p := affine l a
  let r := p.r z
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_le hz.2.2.1,hz.2.2.2⟩
  have hb := Loss.Linear.bellman hl hu ha
  have hc : ContinuousAt p.U r := hb.cont.continuousAt (Icc_mem_nhds hr.1 hr.2)
  apply le_antisymm
  · have hs : Ioo 0 r ⊆ Loss.unit := Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr.2.le)
    apply ContinuousWithinAt.closure_le (s := Ioo 0 r) (hf := hc.continuousWithinAt)
      (hg := continuousWithinAt_const)
    · rw [closure_Ioo hr.1.ne]
      exact ⟨hr.1.le,le_rfl⟩
    exact fun _ ht => le_of_not_gt fun h => ht.2.not_ge (Loss.cut_lo hb.mono (hs ht) h.le)
  · have hs : Ioo r 1 ⊆ Loss.unit := Ioo_subset_Icc_self.trans (Icc_subset_Icc hr.1.le le_rfl)
    apply ContinuousWithinAt.closure_le (s := Ioo r 1) (hf := continuousWithinAt_const)
      (hg := hc.continuousWithinAt)
    · rw [closure_Ioo hr.2.ne]
      exact ⟨le_rfl,hr.2.le⟩
    intro t ht
    apply le_of_not_gt
    intro he
    apply ht.1.not_ge
    change t ≤ (affine l a).r z
    rw [Schedule.r,Loss.cut_hi hb.mono (hs ht) he]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg ht.2.le fun _ _ => (Loss.ind_mem _).1)

theorem pending_le_one (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) : (affine l a).U r ≤ 1 := by
  let p := affine l a
  have hb := Loss.Linear.bellman hl hu ha
  have hanti : AntitoneOn (fun s => p.U s-s) (Icc (0:ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun s => 1-l*p.U s - Loss.gap p s - 1) (hb.cont.sub continuousOn_id) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hb.pending s hs).sub (hasDerivAt_id' s)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact sub_nonpos.mpr (hb.upper_slope hs)
  have he := hanti ⟨le_rfl,zero_le_one⟩ hr hr.1
  simp only [p,hb.zero,sub_zero] at he
  exact (sub_nonpos.mp he).trans hr.2

private theorem spent_mono (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hr : a ≤ r) (hrs : r < s) (hs : s ≤ 1) : spent l a r ≤ spent l a s := by
  have hls : l*s < 1 := (mul_le_of_le_one_right hl.le hs).trans_lt hu
  have hlr := (mul_lt_mul_of_pos_left hrs hl).trans hls
  have hh := (Loss.Linear.bellman hl hu ha).spent
  have hi (x : ℝ) := Loss.cut_int hh x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  rw [← spent_duration hl ha.1 hr hlr,← spent_duration hl ha.1 (hr.trans hrs.le) hls]
  exact intervalIntegral.integral_mono_on zero_le_one (hi _) (hi _) fun _ _ =>
    Loss.ind_le fun h => h.trans (mono_after hl ha.1 hr hrs hls)

private theorem strict_r {q h : ℝ} (hq : q ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (hrs : r < s) (hs : s ≤ 1) :
    cost q a s h < cost q a r h := by
  have hq₀ := hq.1
  have hr' := hrs.le.trans hs
  have hs₀ := hr.trans hrs
  have he : (s^2+s*r+r^2)/3 - a^2/2 ≤ (s+r)/2 := by
    linarith only [sq_nonneg (s-r),sq_nonneg a,mul_le_of_le_one_right hr.le hr',
      mul_le_of_le_one_right hs₀.le hs]
  have hu : (1-q)*((s^2+s*r+r^2)/3-a^2/2) < (s+r)/2 :=
    (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hq.2)).trans_lt
      (mul_lt_of_lt_one_left (by positivity) (sub_lt_self _ hq₀))
  unfold cost meanLen halfSq
  linarith only [mul_lt_mul_of_pos_left hu (sub_pos.mpr hrs)]

private def target (l a r : ℝ) := cost (exp (-l)) a r (spent l a r)

private theorem strict_target (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    StrictAntiOn (target l a) (Icc a 1) := by
  intro r hr s hs hrs
  have hq : exp (-l) ∈ Ioc (0:ℝ) 1 := ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr hl.le)⟩
  have hL := spent_bounds hl ha.1 hr.1 ((mul_le_of_le_one_right hl.le hr.2).trans_lt hu) hr.2
  have hR := spent_bounds hl ha.1 hs.1 ((mul_le_of_le_one_right hl.le hs.2).trans_lt hu) hs.2
  have hr₀ := ha.1.trans_le hr.1
  exact (cost_anti_h hq.1.le (hr₀.le.trans hL.1) (spent_mono hl hu ha hr.1 hrs hs.2)
    hR.2).trans_lt (strict_r hq hr₀ hrs hs.2)


private theorem target_cont (hl : 0 < l) (hu : l < 1) (ha : 0 < a) (hr : r ∈ Icc a 1) :
    ContinuousAt (fun x => target l x r) a := by
  have hd : 0 < 1-delta (l*a)/(l*r) :=
    sub_pos.mpr ((div_lt_one (mul_pos hl (ha.trans_le hr.1))).mpr
      (delta_lt hl ha hr.1 ((mul_le_of_le_one_right hl.le hr.2).trans_lt hu)))
  have he : ContinuousAt (fun x => 1-delta (l*x)/(l*r)) a := by unfold delta; fun_prop
  have hs : ContinuousAt (fun x => spent l x r) a :=
    (continuousAt_const.sub ((he.log hd.ne').div_const l)).min continuousAt_const
  unfold target cost meanLen halfSq
  fun_prop

private theorem alpha (ha : a ∈ Icc (0.5:ℝ) 0.64) : a ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) ha.1,lt_of_le_of_lt ha.2 (by norm_num)⟩

private theorem root_cont (hl : 0 < l) (hu : l < 1) (R : ℝ → ℝ)
    (hr : ∀ a ∈ Icc (0.5:ℝ) 0.64, R a ∈ Ico a 1 ∧ target l a (R a) = 0) :
    ContinuousOn R (Icc 0.5 0.64) := by
  intro a ha
  have hb := alpha ha
  have h₀ := hr a ha
  have hmem := Ico_subset_Icc_self h₀.1
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases hxa : x < a
    · filter_upwards [eventually_mem_nhdsWithin,
        (eventually_gt_nhds hxa).filter_mono nhdsWithin_le_nhds] with b hba hxb
      exact hxb.trans_le (hr b hba).1.1
    obtain ⟨t,hxt,ht⟩ := exists_between hx
    have hat := (le_of_not_gt hxa).trans_lt hxt
    have ht' : t ∈ Icc a 1 := ⟨hat.le,ht.le.trans hmem.2⟩
    have hpos : 0 < target l a t := h₀.2.symm.trans_lt (strict_target hl hu hb ht' hmem ht)
    have hc := (target_cont hl hu hb.1 ht').eventually (eventually_gt_nhds hpos)
    filter_upwards [eventually_mem_nhdsWithin,hc.filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hat).filter_mono nhdsWithin_le_nhds] with b hba hbt hbt'
    have h₁ := hr b hba
    by_contra! hle
    exact hbt.not_ge ((strict_target hl hu (alpha hba) (Ico_subset_Icc_self h₁.1)
      ⟨hbt'.le,ht'.2⟩ (hle.trans_lt hxt)).le.trans h₁.2.le)
  · intro x hx
    obtain ⟨t,ht,htx⟩ := exists_between (lt_min hx h₀.1.2)
    have hat := hmem.1.trans_lt ht
    have ht' : t ∈ Icc a 1 := ⟨hat.le,(lt_min_iff.mp htx).2.le⟩
    have hneg : target l a t < 0 := (strict_target hl hu hb hmem ht' ht).trans_eq h₀.2
    have hc := (target_cont hl hu hb.1 ht').eventually (eventually_lt_nhds hneg)
    filter_upwards [eventually_mem_nhdsWithin,hc.filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hat).filter_mono nhdsWithin_le_nhds] with b hba hbt hbt'
    have h₁ := hr b hba
    by_contra! hle
    exact hbt.not_ge (h₁.2.symm.le.trans (strict_target hl hu (alpha hba) ⟨hbt'.le,ht'.2⟩
      (Ico_subset_Icc_self h₁.1) ((lt_min_iff.mp htx).1.trans_le hle)).le)

end Param
open Param

theorem raised_root {l : ℝ} (hl : l ∈ Icc 0.04 0.455) :
    ∃ Z : ℝ → ℝ, ContinuousOn Z (Icc 0.5 0.64) ∧
      (∀ a ∈ Icc 0.5 0.64, reference l a (Z a) ∧ Z a ≤ 1) ∧
      u l 0.5 < u l 0.565*(1-l*Z 0.5) := by
  have hpos : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have hu : l < 1 := lt_of_le_of_lt hl.2 (by norm_num)
  choose! Z hZ hcut using fun a ha => verified_parameters l a ⟨hl,ha⟩
  let R (a : ℝ) := (affine l a).r (Z a)
  have he (a : ℝ) (ha : a ∈ Icc (0.5:ℝ) 0.64) : (affine l a).U (R a) = Z a :=
    pending_inverse hpos hu (alpha ha) (hZ a ha)
  have hR (a : ℝ) (ha : a ∈ Icc (0.5:ℝ) 0.64) : R a ∈ Ico a 1 ∧ target l a (R a) = 0 := by
    have hr : R a ∈ Ico a 1 := (hZ a ha).2.2
    refine ⟨hr,?_⟩
    rw [target,← cost_eq hpos hu (alpha ha).1 hr.1 hr.2.le,he a ha]
    exact (hZ a ha).2.1
  have hr := root_cont hpos hu R hR
  have hm (a : ℝ) (ha : a ∈ Icc (0.5:ℝ) 0.64) : R a ∈ Ioc (0:ℝ) 1 :=
    ⟨(alpha ha).1.trans_le (hR a ha).1.1,(hR a ha).1.2.le⟩
  refine ⟨Z,?_,?_,hcut _ (by constructor <;> norm_num) rfl⟩
  · have hc : ContinuousOn (fun a => (affine l a).U (R a)) (Icc 0.5 0.64) := by
      have hn (a : ℝ) (ha : a ∈ Icc (0.5:ℝ) 0.64) : R a*l ≠ 0 :=
        (mul_pos (hm a ha).1 hpos).ne'
      simp only [affine,I,pos]
      apply ContinuousOn.div _ _ hn <;> fun_prop
    exact hc.congr fun a ha => (he a ha).symm
  · intro a ha
    exact ⟨hZ a ha,(he a ha).symm.le.trans
      (pending_le_one hpos hu (alpha ha) (Ioc_subset_Icc_self (hm a ha)))⟩

end Sharp.Fixed
