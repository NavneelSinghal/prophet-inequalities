module

public import ProphetSecretary.Proofs.Fixed.RaisedCheckPrices
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.RaisedCheck
open Loss
variable {l a z G d B x k s : ℝ} {ν : Law} {p : Schedule} {φ : Fn}


open Central
attribute [local instance] uniform_prob

/-- At time t, eligibility starts at remaining time max(r, min(h,c)).
When d is still pending, the second argument never affects the positive part. -/
def earlier (r h c t : ℝ) := pos (max r (min h c) - (1-t))

theorem duration (hu : MonotoneOn p.U unit) (hv : MonotoneOn p.v unit)
    (hle : ∀ s ∈ unit, p.v s ≤ p.U s) (x : ℝ) (hz : z ∈ unit) {t : ℝ} (ht : t ∈ unit) :
    p.b z t x = earlier (p.r x) (p.h x) z t := by
  have hr : p.r x ≤ p.h x := intervalIntegral.integral_mono_on zero_le_one
    (cut_int hu x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (cut_int hv x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (fun s hs => ind_le (fun h => (hle s hs).trans_lt h))
  let f := fun u => if z < u then p.U u else p.v u
  have hm : MonotoneOn f unit := by
    intro u hu' v hv' huv
    unfold f
    split_ifs with h₁ h₂ h₂
    · exact hu hu' hv' huv
    · exact False.elim (h₂ (h₁.trans_le huv))
    · exact (hle u hu').trans (hu hu' hv' huv)
    · exact hv hu' hv' huv
  have he : p.b z (t) x =
      ∫ u in (1-t)..1, ind (f u < x) := by
    have hh := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t)
      (fun u => ind (f u < x)) 1
    rw [sub_zero] at hh
    rw [← hh]
    simp only [Schedule.b,Schedule.W,f,lt_sub_iff_add_lt,add_comm z]
  have hp : (∫ u in z..1, ind (f u < x)) = pos (p.r x-z) := by
    refine Eq.trans ?_ (cut_parts hu x hz).2
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hz.2]
    filter_upwards with u hu'
    simp [f,hu'.1]
  have hs : (∫ u in (0:ℝ)..z, ind (f u < x)) = min (p.h x) z := by
    refine Eq.trans ?_ (cut_parts hv x hz).1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz.1]
    intro u hu'
    simp [f,not_lt.mpr hu'.2]
  have ht' : 1-t ∈ unit := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [he,(cut_parts hm x ht').2,cut_split hm x hz,hs,hp,earlier]
  rcases le_total z (p.r x) with h|h
  · rw [min_eq_right (h.trans hr),max_eq_left h,pos,
      show pos (p.r x-z) = p.r x-z from max_eq_left (sub_nonneg.mpr h)]
    ring_nf
    rfl
  · rw [max_eq_right (le_min hr h),show pos (p.r x-z) = 0 from
      max_eq_right (sub_nonpos.mpr h),add_zero]

def length (f : Fn) (x : ℝ) := ∫ u in (0:ℝ)..1, ind (f u < x)

theorem length_unit (f : Fn) (x : ℝ) : length f x ∈ unit := by
  rw [length,intervalIntegral.integral_of_le zero_le_one]
  exact unit_mean (μ:=uniform) (fun _ => ind_mem _)

private theorem lower {f : Fn} (hf : MonotoneOn f unit) (hs : s ∈ unit)
    (he : ∀ t ∈ Ico (0:ℝ) s, f t < x) : s ≤ length f x := by
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have hh := (length_unit f x).1.trans ht.le
  have hm := cut_hi hf ⟨hh,ht'.le.trans hs.2⟩ (he t ⟨hh,ht'⟩)
  unfold length at ht
  rw [hm] at ht
  exact ht.not_ge (le_add_of_nonneg_right (intervalIntegral.integral_nonneg
    (ht'.le.trans hs.2) fun _ _ => (ind_mem _).1))

private theorem extend {f g : Fn} {q : ℝ} (hf : MonotoneOn f unit)
    (hg : MonotoneOn g unit) (hc : ContinuousOn f unit) (h₀ : f 0 ≤ q)
    (he : ∀ t ∈ unit, f t ≤ q → g t = f t)
    (hd : ∀ t ∈ Icc (length f q) 1, g t-t ≤ g (length f q) - length f q)
    (hq : q ≤ x) (hs : s ∈ unit) (hr : s ≤ length f q + (x-q)) :
    s ≤ length g x := by
  let r := length f q
  have hm : r ∈ unit := length_unit _ _
  have hh (t) (ht : t ∈ unit) (ht' : t < r) : f t < q :=
    lt_of_not_ge fun hn => ht'.not_ge (cut_lo hf ht hn)
  have hw : f r ≤ q := by
    rcases hm.1.eq_or_lt with h|h
    · exact (congrArg f h.symm).trans_le h₀
    have hu : Ioo (0:ℝ) r ⊆ unit := Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hm.2)
    apply ContinuousWithinAt.closure_le (s := Ioo 0 r) (hf := (hc r hm).mono hu)
      (hg := continuousWithinAt_const)
    · rw [closure_Ioo h.ne]
      exact ⟨h.le,le_rfl⟩
    exact fun _ ht => (hh _ (hu ht) ht.2).le
  apply lower hg hs
  intro t ht
  have ht' : t ∈ unit := ⟨ht.1,ht.2.le.trans hs.2⟩
  rcases lt_or_ge t r with h|h
  · have hl := hh t ht' h
    exact (he t ht' hl.le).trans_lt (hl.trans_le hq)
  change s ≤ r + (x-q) at hr
  have hu : g t-t ≤ g r - r := hd t ⟨h,ht'.2⟩
  rw [he r hm hw] at hu
  linarith only [hu,hw,ht.2,hr]

structure Cell where
  lo : ℝ
  hi : ℝ
  q : ℝ
  r : ℝ
  h : ℝ

/-- q is the smaller of the left endpoint and the certified lower
bound on the root. The length tests allow downward rounding. -/
structure Cell.Valid (c : Cell) (l a z : ℝ) : Prop where
  qmem : c.q ∈ Icc 0 (min c.lo z)
  rmem : c.r ∈ unit
  hmem : c.h ∈ Icc c.r 1
  pending : c.r ≤ (affine l a).r c.q + (c.lo-c.q)
  spent : c.h ≤ max c.r ((affine l a).h c.q + (c.lo-c.q))

theorem Data.lengths (h : Data l a z p φ) (c : Cell) (hc : c.Valid l a z)
    (hx : c.lo ≤ x) : c.r ≤ p.r x ∧ c.h ≤ p.h x ∧ a ≤ p.h x := by
  have hp := h.affine_bellman
  have hq := (le_min_iff.mp hc.qmem.2)
  have hz := hc.qmem.1.trans hq.2
  have hr : c.r ≤ p.r x := extend hp.mono h.mono hp.cont
    (hp.zero.trans_le hc.qmem.1) (fun _ ht he => h.eq_U ht (he.trans hq.2))
    (fun _ ht => h.slope_U hz (length_unit _ _).1 ht) (hq.1.trans hx)
    hc.rmem (hc.pending.trans (add_le_add le_rfl (sub_le_sub hx le_rfl)))
  have ha : a ≤ length (affine l a).v c.q := by
    apply RaisedCheck.lower hp.spent (Ioo_subset_Icc_self h.alpha)
    intro t ht
    apply lt_of_lt_of_le _ hc.qmem.1
    exact div_neg_of_neg_of_pos (sub_neg.mpr (one_lt_exp_iff.mpr
      (mul_pos_of_neg_of_neg (neg_neg_of_pos h.rate) (sub_neg.mpr ht.2)))) h.rate
  have hv : ContinuousOn (affine l a).v unit := fun u _ =>
    (Linear.v_deriv h.rate a u).continuousAt.continuousWithinAt
  have hv0 := ((Linear.v_sign (s:=0) (a:=a) h.rate).mpr h.alpha.1.le).trans hc.qmem.1
  have he (t) (ht : t ∈ unit) (ht' : t ≤ length (affine l a).v c.q + (x-c.q)) :
      t ≤ p.h x := extend hp.spent h.spent hv hv0
    (fun _ ht he => h.eq_v ht (he.trans hq.2))
    (fun _ ht => h.slope_v hz ha ht) (hq.1.trans hx) ht ht'
  refine ⟨hr,?_,he a (Ioo_subset_Icc_self h.alpha) (ha.trans
    (le_add_of_nonneg_right (sub_nonneg.mpr (hq.1.trans hx))))⟩
  rcases le_max_iff.mp hc.spent with h'|h'
  · refine (h'.trans hr).trans ?_
    exact intervalIntegral.integral_mono_on zero_le_one
      (cut_int h.mono x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
      (cut_int h.spent x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
      (fun s hs => ind_le (fun hh => (h.order s hs).trans_lt hh))
  exact he c.h ⟨hc.rmem.1.trans hc.hmem.1,hc.hmem.2⟩
    (h'.trans (add_le_add le_rfl (sub_le_sub hx le_rfl)))

end Sharp.Fixed.RaisedCheck
