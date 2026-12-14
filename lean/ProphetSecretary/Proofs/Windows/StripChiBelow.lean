module

public import ProphetSecretary.Proofs.Windows.StripChiIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Sharp.Windows.StripDP.Chi
open Single

variable {a : Test} {g Y v lo hi l r c x y : ℝ} {G F f H : Fn}

/-- f is the rounded lower density, and H is the primitive before the
final rescaling of W. No monotonicity of the rounded density is needed. -/
structure Below (a : Test) (G : Fn) (Y lo c : ℝ) (f H : Fn) : Prop where
  integrable : IntervalIntegrable f volume 0 lo
  density : ∀ᵐ z ∂volume.restrict (Icc 0 lo), f z ∈ Icc 0 (dens G 1 Y z)
  cont : ContinuousOn H (Icc 0 lo)
  scale : ∀ x ∈ Icc 0 lo, ∀ y ∈ Icc x lo, c*(H y-H x) ≤ a.p.H y-a.p.H x

namespace Below
variable (h : Below a G Y lo c f H)
include h

theorem int (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ lo) :
    IntervalIntegrable f volume x y :=
  h.integrable.mono_set (by
    rw [uIcc_of_le hxy,uIcc_of_le (hx.trans (hxy.trans hy))]
    exact Icc_subset_Icc hx hy)

theorem mass (hp : Positive G 1 Y) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ lo)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hyr : y ≤ r) (hr : r ≤ Y) :
    (moments f H x y).A ∈ Icc 0 (moments (dens G 1 Y) a.p.H l r).A := by
  have hh := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx hy) h.density
  have hi := h.int hx hxy hy
  constructor
  · have hh' := intervalIntegral.integral_mono_ae_restrict hxy (f := fun _ => 0)
      intervalIntegrable_const hi (hh.mono fun _ hz => hz.1)
    simpa [moments] using hh'
  · have ht := hp.dens_cont
    have hlr := hlx.trans (hxy.trans hyr)
    exact (intervalIntegral.integral_mono_ae_restrict hxy hi
      ((ht.mono (Icc_subset_Icc hx (hyr.trans hr))).intervalIntegrable_of_Icc hxy)
      (hh.mono fun _ hz => hz.2)).trans (intervalIntegral.integral_mono_interval hlx hxy hyr
        (ae_of_all _ fun _ => one_div_nonneg.mpr (sq_nonneg _))
        ((ht.mono (Icc_subset_Icc hl hr)).intervalIntegrable_of_Icc hlr))

private theorem compare {U V : Fn} (hp : Positive G 1 Y)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ lo)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hyr : y ≤ r) (hr : r ≤ Y)
    (hu : ContinuousOn U (Icc 0 lo)) (hv : ContinuousOn V unit)
    (hs : ∀ z ∈ Icc x y, c*U z ≤ V z) (hn : ∀ z ∈ Icc l r, 0 ≤ V z) :
    c*(∫ z in x..y, f z * U z) ≤ ∫ z in l..r, dens G 1 Y z * V z := by
  have hh := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx hy) h.density
  have hi := (h.int hx hxy hy).mul_continuousOn (hu.mono
    (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy))
  have ht : ContinuousOn (fun z => dens G 1 Y z * V z) (Icc 0 Y) :=
    hp.dens_cont.mul (hv.mono hp.sub)
  have hlr := hlx.trans (hxy.trans hyr)
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_ae_restrict hxy (hi.const_mul _)
    ((ht.mono (Icc_subset_Icc hx (hyr.trans hr))).intervalIntegrable_of_Icc hxy) ?_).trans
    (intervalIntegral.integral_mono_interval hlx hxy hyr ?_
      ((ht.mono (Icc_subset_Icc hl hr)).intervalIntegrable_of_Icc hlr))
  · filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with z hz hz'
    change c*(f z * U z) ≤ dens G 1 Y z * V z
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hs z hz') hz.1).trans
      (mul_le_mul_of_nonneg_right hz.2 (hn z (Icc_subset_Icc hlx hyr hz')))
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hz =>
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (hn _ (Ioc_subset_Icc_self hz))

theorem left_gap (ha : a.p.valid g) (hp : Positive G 1 Y) (hl : 0 ≤ l) (hlv : l ≤ v)
    (hvx : v ≤ x) (hx : x ≤ lo) (hxy : x ≤ y) (hy : y ≤ Y) :
    c * (moments f H 0 l).gap (H x) ≤ (left a G Y v).gap (a.p.H y) := by
  have hl₀ := hlv.trans (hvx.trans hx)
  have hv := hl.trans hlv
  have hv' := hvx.trans (hxy.trans hy)
  have hs : Icc 0 v ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hv'
  have hu : y ∈ unit := hp.sub ⟨hv.trans (hvx.trans hxy),hy⟩
  have hx' : x ∈ unit := hp.sub ⟨hv.trans hvx,hxy.trans hy⟩
  rw [left,gap_int (h.int le_rfl hl hl₀)
    (by rw [uIcc_of_le hl]; exact h.cont.mono (Icc_subset_Icc le_rfl hl₀)),
    gap_int ((hp.dens_cont.mono hs).intervalIntegrable_of_Icc hv)
    (by rw [uIcc_of_le hv]; exact (H_cont ha).mono (hs.trans hp.sub))]
  apply h.compare hp le_rfl hl hl₀ le_rfl le_rfl hlv hv'
    (continuousOn_const.sub h.cont) (continuousOn_const.sub (H_cont ha))
  · intro z hz
    exact (h.scale _ (Icc_subset_Icc le_rfl hl₀ hz) _ ⟨hz.2.trans (hlv.trans hvx),hx⟩).trans
      (sub_le_sub_right (H_mono ha hx' hu hxy) _)
  · exact fun _ hz => sub_nonneg.mpr (H_mono ha (hp.sub (hs hz)) hu (hz.2.trans (hvx.trans hxy)))

theorem right_gap (ha : a.p.valid g) (hp : Positive G 1 Y) (hv : 0 ≤ v) (hvr : v ≤ r)
    (hr : r ≤ lo) (hy : lo ≤ Y) :
    c * (-(moments f H r lo).gap (H v)) ≤ -(right a G Y v).gap (a.p.H v) := by
  have hr₀ := hv.trans hvr
  have hv' := hvr.trans (hr.trans hy)
  have hs : Icc v Y ⊆ Icc 0 Y := Icc_subset_Icc hv le_rfl
  rw [right,gap_int (h.int hr₀ hr le_rfl)
    (by rw [uIcc_of_le hr]; exact h.cont.mono (Icc_subset_Icc hr₀ le_rfl)),
    gap_int ((hp.dens_cont.mono hs).intervalIntegrable_of_Icc hv')
    (by rw [uIcc_of_le hv']; exact (H_cont ha).mono (hs.trans hp.sub)),
    ← intervalIntegral.integral_neg,← intervalIntegral.integral_neg]
  simp only [← mul_neg,neg_sub]
  apply h.compare hp hr₀ hr le_rfl hv hvr hy le_rfl
    (h.cont.sub continuousOn_const) ((H_cont ha).sub continuousOn_const)
  · exact fun _ hz => h.scale _ ⟨hv,hvr.trans hr⟩ _ ⟨hvr.trans hz.1,hz.2⟩
  · exact fun _ hz => sub_nonneg.mpr (H_mono ha (hp.sub ⟨hv,hv'⟩) (hp.sub (hs hz)) hz.1)

theorem cross (ha : a.p.valid g) (hp : Positive G 1 Y) (hl : 0 ≤ l) (hlv : l ≤ v)
    (hvr : v ≤ r) (hr : r ≤ lo) (hy : lo ≤ Y) :
    c * (moments f H 0 l).cross (moments f H r lo) ≤
      (left a G Y v).cross (right a G Y v) := by
  have hv : v ∈ Icc 0 Y := ⟨hl.trans hlv,hvr.trans (hr.trans hy)⟩
  have hl' := hlv.trans (hvr.trans hr)
  have hlm := h.mass hp le_rfl hl hl' le_rfl le_rfl hlv hv.2
  have hrm := h.mass hp (hv.1.trans hvr) hr le_rfl hv.1 hvr hy le_rfl
  have hg := h.left_gap ha hp hl hlv le_rfl (hvr.trans hr) le_rfl hv.2
  have hg' := h.right_gap ha hp hv.1 hvr hr hy
  rw [cross_eq _ _ (H v),cross_eq _ _ (a.p.H v),mul_add,mul_left_comm,← mul_assoc c]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left hg' hlm.1).trans (mul_le_mul_of_nonneg_right hlm.2
      (good_right ha hp hv)))
    ((mul_le_mul_of_nonneg_right hg hrm.1).trans (mul_le_mul_of_nonneg_left hrm.2
      (good_left ha hp hv (left_mem_Icc.mpr hv.2))))

end Below
end Sharp.Windows.StripDP.Chi

