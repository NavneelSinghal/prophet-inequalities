module

public import ProphetSecretary.Proofs.Fixed.DirectMarkSlope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck.Mark
open Loss
variable {l a x y z s m : ℝ} {f w : Fn}


/-! Integrating the crossing-time estimate of fix-num.tex 362–368.
For a threshold f with derivative at least m, the Jensen gap on each
side of the crossing is bounded by the area of a triangle of slope m.
This argument includes crossings at the endpoints and thresholds whose
range misses the interpolated mark. -/

variable {c α β : ℝ}

open intervalIntegral

theorem triangle (hm : 0 < m) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    (∫ t in (0:ℝ)..c, pos (x-m*t)) ≤ x^2/(2*m) := by
  let b := min c (x/m)
  have hb : b ∈ Icc 0 c := ⟨le_min hc (div_nonneg hx hm.le),min_le_left _ _⟩
  have ha : Continuous (fun t => pos (x-m*t)) := by unfold pos; fun_prop
  have he : (∫ t in b..c, pos (x-m*t)) = 0 := by
    refine (intervalIntegral.integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIoc_of_le hb.2]
    filter_upwards with t ht
    have hu := (min_lt_iff.mp ht.1).resolve_left ht.2.not_gt
    exact max_eq_right (sub_nonpos.mpr ((div_lt_iff₀' hm).mp hu).le)
  rw [← integral_add_adjacent_intervals (ha.intervalIntegrable 0 b)
    (ha.intervalIntegrable b c),he,add_zero]
  have hw : (∫ t in (0:ℝ)..b, pos (x-m*t)) = ∫ t in (0:ℝ)..b, x-m*t := by
    apply integral_congr
    rw [uIcc_of_le hb.1]
    intro t ht
    exact max_eq_left (sub_nonneg.mpr ((le_div_iff₀' hm).mp (ht.2.trans (min_le_right _ _))))
  rw [hw,integral_sub intervalIntegrable_const
    (show IntervalIntegrable (fun t => m*t) volume 0 b from (continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_id,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (x-m*b)]

def Cross (m : ℝ) (f : Fn) :=
  ∀ s ∈ unit, ∀ t ∈ unit, s ≤ t → m*(t-s) ≤ f t - f s

theorem crossing {g : Fn} (hc : ContinuousOn f unit)
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f (g s) s)
    (hl : ∀ s ∈ Ioo (0:ℝ) 1, m ≤ g s) : Cross m f := by
  have hh : MonotoneOn (fun s => f s - m*s) unit := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f':=fun s => g s - m*1) (hc.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hd s hs).sub ((hasDerivAt_id' s).const_mul m)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [mul_one]
      exact sub_nonneg.mpr (hl s hs)
  intro s hs t ht hst
  linarith only [hh hs ht hst]

theorem cut (hf : ContinuousOn f unit) (hc : Cross m f) (z : ℝ) :
    ∃ c ∈ unit, (∀ s ∈ Ioo (0:ℝ) c, f s ≤ z-m*(c-s)) ∧
      (∀ s ∈ Ioo c 1, z+m*(s-c) ≤ f s) := by
  have h0 : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
  by_cases hz : z ≤ f 0
  · exact ⟨0,h0,fun _ hs => False.elim (hs.1.not_ge hs.2.le),fun s hs => by
      linarith only [hz,hc 0 h0 s (Ioo_subset_Icc_self hs) hs.1.le]⟩
  by_cases hz' : f 1 ≤ z
  · exact ⟨1,h1,fun s hs => by
      linarith only [hz',hc s (Ioo_subset_Icc_self hs) 1 h1 hs.2.le],
      fun _ hs => False.elim (hs.1.not_ge hs.2.le)⟩
  obtain ⟨c,hc',rfl⟩ := intermediate_value_Icc zero_le_one hf
    (show z ∈ Icc (f 0) (f 1) from ⟨le_of_not_ge hz,le_of_not_ge hz'⟩)
  refine ⟨c,hc',?_,?_⟩
  · intro s hs
    linarith only [hc s ⟨hs.1.le,hs.2.le.trans hc'.2⟩ c hc' hs.2.le]
  · intro s hs
    linarith only [hc c hc' s ⟨hc'.1.trans hs.1.le,hs.2.le⟩ hs.1.le]

def part (w f : Fn) (x s : ℝ) := w s * pos (f s-x)
def area (w f : Fn) (x : ℝ) := ∫ s in (0:ℝ)..1, part w f x s

theorem part_int (hw : ContinuousOn w unit) (hf : ContinuousOn f unit) (x : ℝ) :
    IntervalIntegrable (part w f x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact hw.mul ((hf.sub continuousOn_const).sup continuousOn_const)

private theorem bounded {g : Fn} (hm : 0 < m) (hf : ContinuousOn f unit)
    (hc : Cross m f) (hg : IntervalIntegrable g volume 0 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : x ≤ z) (hy : z ≤ y)
    (left : ∀ s ∈ unit, f s ≤ z → g s ≤ α * pos (f s-x))
    (right : ∀ s ∈ unit, z ≤ f s → g s ≤ β * pos (y-f s)) :
    (∫ s in (0:ℝ)..1, g s) ≤ α*((z-x)^2/(2*m)) + β*((y-z)^2/(2*m)) := by
  obtain ⟨c,hc',hl,hr⟩ := cut hf hc z
  have hl' : IntervalIntegrable g volume 0 c := hg.mono_set
    (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact hc'))
  have hr' : IntervalIntegrable g volume c 1 := hg.mono_set
    (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact hc') right_mem_uIcc)
  rw [← integral_add_adjacent_intervals hl' hr']
  apply add_le_add
  · have hh := triangle hm (sub_nonneg.mpr hx) hc'.1
    have heq := integral_comp_sub_left (a:=0) (b:=c) (fun u => pos (z-x-m*u)) c
    rw [sub_self,sub_zero] at heq
    rw [← heq] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hα)
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo hc'.1 hl'
      ((show Continuous (fun t => α*pos (z-x-m*(c-t))) by unfold pos; fun_prop).intervalIntegrable _ _) ?_
    intro s hs
    have hs' : s ∈ unit := ⟨hs.1.le,hs.2.le.trans hc'.2⟩
    have hu := (hl s hs).trans (sub_le_self _ (mul_nonneg hm.le (sub_nonneg.mpr hs.2.le)))
    exact (left s hs' hu).trans
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith only [hl s hs]) le_rfl) hα)
  · have hh := triangle hm (sub_nonneg.mpr hy) (sub_nonneg.mpr hc'.2)
    have heq := integral_comp_sub_right (a:=c) (b:=1) (fun u => pos (y-z-m*u)) c
    rw [sub_self] at heq
    rw [← heq] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hβ)
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo hc'.2 hr'
      ((show Continuous (fun t => β*pos (y-z-m*(t-c))) by unfold pos; fun_prop).intervalIntegrable _ _) ?_
    intro s hs
    have hs' : s ∈ unit := ⟨hc'.1.trans hs.1.le,hs.2.le⟩
    have hu : z ≤ f s := (le_add_of_nonneg_right
      (mul_nonneg hm.le (sub_nonneg.mpr hs.1.le))).trans (hr s hs)
    exact (right s hs' hu).trans
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith only [hr s hs]) le_rfl) hβ)

theorem tent {P e : Fn} {ε : ℝ} (hm : 0 < m) (hf : ContinuousOn P unit)
    (hc : Cross m P) (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : α+β = 1) (hε : 0 ≤ ε)
    (hi : IntervalIntegrable e volume 0 1)
    (hb : ∀ s ∈ unit, e s ≤ min (α * pos (P s)) (β * pos (ε-P s))) :
    (∫ s in (0:ℝ)..1, e s) ≤ α*β*ε^2/(2*m) := by
  have hh := bounded hm hf hc hi hα hβ (mul_nonneg hβ hε)
    (mul_le_of_le_one_left hε (show β ≤ 1 by linarith))
    (fun s hs _ => by simpa only [sub_zero] using (le_min_iff.mp (hb s hs)).1)
    (fun s hs _ => (le_min_iff.mp (hb s hs)).2)
  rw [sub_zero,show ε-β*ε = α*ε by linarith only [congrArg (· * ε) he]] at hh
  refine hh.trans_eq ?_
  field_simp
  linarith only [congrArg (· * (α*β*ε^2)) he]

theorem jensen (hm : 0 < m) (hf : ContinuousOn f unit)
    (hc : Cross m f) (hw : ContinuousOn w unit) (hb : ∀ s ∈ unit, w s ∈ unit)
    (hxy : x ≤ y) (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : α+β = 1) (hz : z = α*x+β*y) :
    α*area w f x + β*area w f y - area w f z ≤
      α*((z-x)^2/(2*m)) + β*((y-z)^2/(2*m)) := by
  have hx : x ≤ z := by linarith only [hz,mul_le_mul_of_nonneg_left hxy hβ,congrArg (· * x) he]
  have hy : z ≤ y := by linarith only [hz,mul_le_mul_of_nonneg_left hxy hα,congrArg (· * y) he]
  let g := fun s => α*part w f x s + β*part w f y s - part w f z s
  have hi := part_int hw hf
  have hg : IntervalIntegrable g volume 0 1 :=
    (((hi x).const_mul α).add ((hi y).const_mul β)).sub (hi z)
  have hg' : α*area w f x + β*area w f y - area w f z = ∫ s in (0:ℝ)..1, g s := by
    unfold g area
    rw [integral_sub (((hi x).const_mul α).add ((hi y).const_mul β)) (hi z),
      integral_add ((hi x).const_mul α) ((hi y).const_mul β),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [hg']
  apply bounded hm hf hc hg hα hβ hx hy
  · intro s hs' hu
    unfold g part
    rw [show pos (f s-y) = 0 from max_eq_right (sub_nonpos.mpr (hu.trans hy)),
      show pos (f s-z) = 0 from max_eq_right (sub_nonpos.mpr hu)]
    simp only [mul_zero,add_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (show 0 ≤ pos (f s-x) from le_max_right _ _) (hb s hs').2) hα
  · intro s hs' hu
    have hh' : g s = β*(w s*pos (y-f s)) := by
      unfold g part
      rw [show pos (f s-x) = f s-x from max_eq_left (sub_nonneg.mpr (hx.trans hu)),
        show pos (f s-z) = f s-z from max_eq_left (sub_nonneg.mpr hu)]
      have hid : pos (f s-y) = (f s-y) + pos (y-f s) := by
        unfold pos
        rcases le_total (f s) y with h|h
        · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
        rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
      rw [hid,hz]
      linarith only [congrArg (· * (w s * f s)) he]
    rw [hh']
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (show 0 ≤ pos (y-f s) from le_max_right _ _) (hb s hs').2) hβ


theorem upper (hm : 0 < m) (hf : ContinuousOn f unit)
    (hc : Cross m f) (hw : ContinuousOn w unit) (hb : ∀ s ∈ unit, w s ∈ unit) :
    Upper (1/m) unit (area w f) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u _ v _ α β hα hβ he
  simp only [smul_eq_mul]
  let z := α*u+β*v
  have hh : α*area w f u + β*area w f v - area w f z ≤
      α*((z-u)^2/(2*m)) + β*((v-z)^2/(2*m)) := by
    rcases le_total u v with h|h
    · exact jensen hm hf hc hw hb h hα hβ he rfl
    have hl := jensen (z:=z) hm hf hc hw hb h hβ hα ((add_comm _ _).trans he) (add_comm _ _)
    rw [show (z-v)^2 = (v-z)^2 by ring,show (u-z)^2 = (z-u)^2 by ring] at hl
    linarith only [hl]
  have hid : α*((z-u)^2/(2*m)) + β*((v-z)^2/(2*m)) =
      α*(1/m*u^2/2)+β*(1/m*v^2/2) - 1/m*z^2/2 := by
    field_simp
    linarith only [congrArg (· * z^2) he,congrArg (· * z) (show z = α*u+β*v from rfl)]
  rw [hid] at hh
  unfold z at hh
  linarith only [hh]

end Sharp.Fixed.DirectCheck.Mark
