module

public import ProphetSecretary.Proofs.Windows.StripKernelCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Topology
namespace Sharp.Windows.StripDP.Kernel
open Single

variable {G F : Fn} {b hi lo x y : ℝ}

/-- Reciprocal moments with a fixed continuous numerator. -/
def J (G F : Fn) (b : ℝ) (k : ℕ) (y : ℝ) :=
  ∫ u in (0:ℝ)..y, F u/(ζ G b y u)^k

def rise (G F : Fn) (b : ℝ) (k : ℕ) (y : ℝ) :=
  F y + k*b*G y * J G F b (k+1) y

private lemma triangle {Y : ℝ} (hy : 0 ≤ Y) (f : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (Function.uncurry f) (Icc 0 Y ×ˢ Icc 0 Y)) :
    IntervalIntegrable (fun y => ∫ z in y..Y, f y z) volume 0 Y ∧
    IntervalIntegrable (fun z => ∫ y in (0:ℝ)..z, f y z) volume 0 Y ∧
    (∫ y in (0:ℝ)..Y, ∫ z in y..Y, f y z) =
    (∫ z in (0:ℝ)..Y, ∫ y in (0:ℝ)..z, f y z) := by
  let μ := volume.restrict (Ioc 0 Y)
  let T := {w : ℝ × ℝ | w.1 < w.2}
  let L (y z : ℝ) := T.indicator (Function.uncurry f) (y,z)
  have hj : Integrable (Function.uncurry L) (μ.prod μ) := by
    refine Integrable.indicator (f := Function.uncurry f) ?_
      (measurableSet_lt measurable_fst measurable_snd)
    unfold μ
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ hw => ⟨Ioc_subset_Icc_self hw.1,Ioc_subset_Icc_self hw.2⟩)
  have he : (fun y => ∫ z, L y z ∂μ) =ᵐ[μ] (fun y => ∫ z in y..Y, f y z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hl : L y = (Ioi y).indicator (f y) := by ext; simp [L,T,indicator]
    rw [hl,show μ = volume.restrict (Ioc 0 Y) from rfl,setIntegral_indicator measurableSet_Ioi,
        Ioc_inter_Ioi,sup_eq_right.mpr hy.1.le,intervalIntegral.integral_of_le hy.2]
  have he' : (fun z => ∫ y, L y z ∂μ) =ᵐ[μ] (fun z => ∫ y in (0:ℝ)..z, f y z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hl : (fun y => L y z) = (Iio z).indicator (fun y => f y z) := by ext; simp [L,T,indicator]
    rw [hl,show μ = volume.restrict (Ioc 0 Y) from rfl,setIntegral_indicator measurableSet_Iio,
        Measure.restrict_congr_set (Filter.EventuallyEqSet.rfl.inter Iio_ae_eq_Iic),
        Ioc_inter_Iic,inf_eq_right.mpr hz.2,intervalIntegral.integral_of_le hz.1.le]
  rw [intervalIntegral.integral_of_le hy,intervalIntegral.integral_of_le hy,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hy,intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  exact ⟨hj.integral_prod_left.congr he,hj.integral_prod_right.congr he',
    (integral_congr_ae he.symm).trans ((integral_integral_swap hj).trans (integral_congr_ae he'))⟩

namespace Flow
variable (h : Positive G b hi)
include h

theorem int (hx : x ∈ Icc 0 hi) : IntervalIntegrable G volume 0 x :=
  (h.cont.mono (Icc_subset_Icc le_rfl (h.sub hx).2)).intervalIntegrable_of_Icc hx.1

theorem zm (hx : x ∈ Icc 0 hi) (hy : y ∈ Icc 0 hi) :
    0 < ζ G b y x := by
  refine (h.zpos x hx).trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ h.hb) _)
  rw [← intervalIntegral.integral_interval_sub_left (int h hy) (int h hx),
      ← intervalIntegral.integral_interval_sub_left (int h (right_mem_Icc.mpr h.hy.1)) (int h hx)]
  apply sub_le_sub_right
  rw [← sub_nonneg,intervalIntegral.integral_interval_sub_left (int h (right_mem_Icc.mpr h.hy.1))
    (int h hy)]
  exact intervalIntegral.integral_nonneg hy.2 fun _ hw => (h.pos _ (h.sub ⟨hy.1.trans hw.1,hw.2⟩)).le

theorem zc : ContinuousOn (fun w : ℝ × ℝ => ζ G b w.2 w.1) (Icc 0 hi ×ˢ Icc 0 hi) := by
  let q y := ∫ u in (0:ℝ)..y, G u
  have hc : ContinuousOn q (Icc 0 hi) := by
    have hi' : IntegrableOn G (uIcc 0 hi) volume := by
      rw [uIcc_of_le h.hy.1]; exact (h.cont.mono h.sub).integrableOn_Icc
    simpa [q,uIcc_of_le h.hy.1] using intervalIntegral.continuousOn_primitive_interval hi'
  refine ContinuousOn.congr (show ContinuousOn (fun w : ℝ × ℝ => 1-b*(q w.2-q w.1)) (Icc 0 hi ×ˢ Icc 0 hi) from continuousOn_const.sub (continuousOn_const.mul
    ((hc.comp continuous_snd.continuousOn (fun _ (hw : _ ∈ Icc 0 hi ×ˢ Icc 0 hi) => hw.2)).sub
     (hc.comp continuous_fst.continuousOn (fun _ (hw : _ ∈ Icc 0 hi ×ˢ Icc 0 hi) => hw.1))))) ?_
  intro w hw
  simp only [ζ,q,
    intervalIntegral.integral_interval_sub_left (int h hw.2) (int h hw.1)]


theorem shorten (hy : y ∈ Icc 0 hi) : Positive G b y :=
  ⟨h.cont,h.hb,h.sub hy,h.pos,fun _ hu => zm h ⟨hu.1,hu.2.trans hy.2⟩ hy⟩

private theorem fixed (hx : x ∈ Icc 0 hi) (c : ℝ) (k : ℕ) :
    c/(ζ G b hi x)^k =
      c + ∫ z in x..hi, (k:ℝ)*b*G z * (c/(ζ G b z x)^(k+1)) := by
  let Z z := ζ G b z x
  have hs : Icc x hi ⊆ Icc 0 hi := Icc_subset_Icc hx.1 le_rfl
  have hz : ContinuousOn Z (Icc x hi) :=
    (zc h).comp (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨hx,hs hu⟩
  have hd (z : ℝ) (hz : z ∈ Ioo x hi) : HasDerivAt Z (-(b*G z)) z := by
    have hu := hs (Ioo_subset_Icc_self hz)
    have hc := h.cont.mono (hs.trans h.sub)
    have hj : IntervalIntegrable G volume x z :=
      (hc.mono (Icc_subset_Icc le_rfl hz.2.le)).intervalIntegrable_of_Icc hz.1.le
    have H := intervalIntegral.integral_hasDerivAt_right hj
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz)
      (hc.continuousAt (Icc_mem_nhds hz.1 hz.2))
    simpa [Z,ζ] using ((H.const_mul b).const_sub (1:ℝ))
  have hd' (z : ℝ) (hu : z ∈ Ioo x hi) :
      HasDerivAt (fun z => c/(Z z)^k) ((k:ℝ)*b*G z * (c/(Z z)^(k+1))) z := by
    have hp : Z z ≠ 0 := (zm h hx (hs (Ioo_subset_Icc_self hu))).ne'
    convert (hasDerivAt_const z c).div ((hd z hu).pow k) (pow_ne_zero _ hp) using 1
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,pow_succ,Pi.pow_apply]
      field_simp
      ring
  have hc : ContinuousOn (fun z => c/(Z z)^k) (Icc x hi) :=
    continuousOn_const.div (hz.pow k) fun z hu => pow_ne_zero _ (zm h hx (hs hu)).ne'
  have hj : IntervalIntegrable (fun z => (k:ℝ)*b*G z * (c/(Z z)^(k+1))) volume x hi :=
    ((continuousOn_const.mul (h.cont.mono (hs.trans h.sub))).mul
      (continuousOn_const.div (hz.pow _) (fun z hu =>
        pow_ne_zero _ (zm h hx (hs hu)).ne'))).intervalIntegrable_of_Icc hx.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hc hd' hj]
  simp [Z,ζ]

theorem primitive (hf : ContinuousOn F unit) (k : ℕ) :
    IntervalIntegrable (rise G F b k) volume 0 hi ∧
    J G F b k hi = ∫ z in (0:ℝ)..hi, rise G F b k z := by
  let f y z := (k:ℝ)*b*G z * (F y/(ζ G b z y)^(k+1))
  have hg : ContinuousOn (fun w : ℝ × ℝ => G w.2) (Icc 0 hi ×ˢ Icc 0 hi) :=
    h.cont.comp continuous_snd.continuousOn (fun _ hw => h.sub hw.2)
  have hc : ContinuousOn (fun w : ℝ × ℝ => F w.1) (Icc 0 hi ×ˢ Icc 0 hi) :=
    hf.comp continuous_fst.continuousOn (fun _ hw => h.sub hw.1)
  have hc' : ContinuousOn (Function.uncurry f) (Icc 0 hi ×ˢ Icc 0 hi) :=
    (continuousOn_const.mul hg).mul (hc.div ((zc h).pow _) fun _ hw =>
      pow_ne_zero _ (zm h hw.1 hw.2).ne')
  obtain ⟨hi₀,hi₁,he⟩ := triangle h.hy.1 f hc'
  have he' : (fun z => ∫ y in (0:ℝ)..z, f y z) =
      fun z => (k:ℝ)*b*G z * J G F b (k+1) z := by
    ext z; simp only [f,J,intervalIntegral.integral_const_mul]
  rw [he'] at hi₁ he
  have hfi := (hf.mono h.sub).intervalIntegrable_of_Icc (μ := volume) h.hy.1
  refine ⟨hfi.add hi₁,?_⟩
  unfold rise
  rw [intervalIntegral.integral_add hfi hi₁,← he,← intervalIntegral.integral_add hfi hi₀]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.hy.1]
  exact fun _ hx => fixed h hx _ k

theorem step (hf : ContinuousOn F unit) (k : ℕ)
    (hx : x ∈ Icc 0 hi) (hy : y ∈ Icc 0 hi) :
    J G F b k y - J G F b k x = ∫ z in x..y, rise G F b k z := by
  obtain ⟨hi,he⟩ := primitive (shorten h hy) hf k
  obtain ⟨hi',he'⟩ := primitive (shorten h hx) hf k
  rw [he,he',intervalIntegral.integral_interval_sub_left hi hi']


theorem J_nonneg (hF : ∀ t ∈ unit, 0 ≤ F t) (k : ℕ) (hx : x ∈ Icc 0 hi) :
    0 ≤ J G F b k x :=
  intervalIntegral.integral_nonneg hx.1 fun _ hu => div_nonneg
    (hF _ (h.sub ⟨hu.1,hu.2.trans hx.2⟩))
    (pow_nonneg ((shorten h hx).zpos _ hu).le _)

theorem J_mono (hf : ContinuousOn F unit) (hF : ∀ t ∈ unit, 0 ≤ F t) (k : ℕ) :
    MonotoneOn (J G F b k) (Icc 0 hi) := by
  intro x hx y hy hxy
  rw [← sub_nonneg,step h hf k hx hy]
  refine intervalIntegral.integral_nonneg hxy fun z hz => ?_
  have hu : z ∈ Icc 0 hi := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  exact add_nonneg (hF _ (h.sub hu)) (mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.hb) (h.pos _ (h.sub hu)).le)
    (J_nonneg h hF _ hu))

theorem rise_int (hf : ContinuousOn F unit) (k : ℕ) (hx : x ∈ Icc 0 hi)
    (hy : y ∈ Icc 0 hi) (hxy : x ≤ y) : IntervalIntegrable (rise G F b k) volume x y :=
  (primitive h hf k).1.mono_set (by
    rw [uIcc_of_le hxy,uIcc_of_le h.hy.1]
    exact Icc_subset_Icc hx.1 hy.2)

end Flow
end Sharp.Windows.StripDP.Kernel

