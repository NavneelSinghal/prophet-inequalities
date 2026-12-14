module

public import ProphetSecretary.Proofs.Windows.StripKernelCurvature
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

namespace Flow

def drift (G F : Fn) (b x : ℝ) := F x/G x + 2*b*J G F b 3 x

variable (h : Positive G b hi)
include h

theorem drift_mono (hd : AntitoneOn G unit) (hc : ContinuousOn F unit)
    (hf : MonotoneOn F unit) (hn : ∀ t ∈ unit, 0 ≤ F t) :
    MonotoneOn (drift G F b) (Icc 0 hi) := by
  intro x hx y hy hxy
  exact add_le_add (div_le_div₀ (hn y (h.sub hy)) (hf (h.sub hx) (h.sub hy) hxy)
    (h.pos y (h.sub hy)) (hd (h.sub hx) (h.sub hy) hxy))
    (mul_le_mul_of_nonneg_left (J_mono h hc hn 3 hx hy hxy) (mul_nonneg (by norm_num) h.hb))

theorem drift_eq (F : Fn) (hx : x ∈ Icc 0 hi) :
    drift G F b x * G x = rise G F b 2 x := by
  unfold drift rise
  rw [add_mul,div_mul_cancel₀ _ (h.pos _ (h.sub hx)).ne']
  norm_num; ring

theorem secant (hd : AntitoneOn G unit) (hc : ContinuousOn F unit)
    (hf : MonotoneOn F unit) (hn : ∀ t ∈ unit, 0 ≤ F t)
    (hx : x ∈ Icc 0 hi) (hy : y ∈ Icc 0 hi) (hxy : x ≤ y) :
    drift G F b x * (∫ t in x..y, G t) ≤ J G F b 2 y - J G F b 2 x ∧
    J G F b 2 y - J G F b 2 x ≤ drift G F b y * (∫ t in x..y, G t) := by
  rw [step h hc 2 hx hy,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hi' : IntervalIntegrable G volume x y :=
    (h.cont.mono (Icc_subset_Icc hx.1 (h.sub hy).2)).intervalIntegrable_of_Icc hxy
  have hm := drift_mono h hd hc hf hn
  have hs : Icc x y ⊆ Icc 0 hi := Icc_subset_Icc hx.1 hy.2
  have hj := rise_int h hc 2 hx hy hxy
  constructor
  · apply intervalIntegral.integral_mono_on hxy (hi'.const_mul _) hj
    intro t ht
    rw [← drift_eq h F (hs ht)]
    exact mul_le_mul_of_nonneg_right (hm hx (hs ht) ht.1) (h.pos _ (h.sub (hs ht))).le
  · apply intervalIntegral.integral_mono_on hxy hj (hi'.const_mul _)
    intro t ht
    rw [← drift_eq h F (hs ht)]
    exact mul_le_mul_of_nonneg_right (hm (hs ht) hy ht.2) (h.pos _ (h.sub (hs ht))).le

def shift (G : Fn) (lo hi : ℝ) :=
  (hi-lo)*(G lo-G hi)/(4*(∫ u in lo..hi, G u))

theorem upper_chord {z C D : ℝ} (hd : AntitoneOn G unit)
    (hc : ContinuousOn F unit) (hf : MonotoneOn F unit) (hn : ∀ t ∈ unit, 0 ≤ F t)
    (hl : 0 ≤ lo) (hw : lo < hi) (hC : J G F b 2 lo ≤ C) (hD : J G F b 2 hi ≤ D)
    (hCD : C ≤ D) (hz : z ∈ Icc (0:ℝ) 1) :
    J G F b 2 (line z lo hi) ≤ line z C D + (D-C)*shift G lo hi := by
  let m := line z lo hi
  let A := ∫ u in lo..m, G u
  let B := ∫ u in m..hi, G u
  let T := ∫ u in lo..hi, G u
  have hm : m ∈ Icc lo hi := line_in hw.le hz
  have hx : lo ∈ Icc 0 hi := ⟨hl,hw.le⟩
  have hy : hi ∈ Icc (0:ℝ) hi := right_mem_Icc.mpr h.hy.1
  have hu : m ∈ Icc 0 hi := ⟨hl.trans hm.1,hm.2⟩
  have hs : Icc lo hi ⊆ unit := Icc_subset_Icc hl h.hy.2
  have int' : IntervalIntegrable G volume lo m :=
    (h.cont.mono (Icc_subset_Icc hl (h.sub hu).2)).intervalIntegrable_of_Icc hm.1
  have int'' : IntervalIntegrable G volume m hi :=
    (h.cont.mono (Icc_subset_Icc hu.1 h.hy.2)).intervalIntegrable_of_Icc hm.2
  have ht : A+B=T := intervalIntegral.integral_add_adjacent_intervals int' int''
  have ha : 0 ≤ A := intervalIntegral.integral_nonneg hm.1 fun _ hv =>
    (h.pos _ (hs ⟨hv.1,hv.2.trans hm.2⟩)).le
  have hb : 0 ≤ B := intervalIntegral.integral_nonneg hm.2 fun _ hv =>
    (h.pos _ (hs ⟨hm.1.trans hv.1,hv.2⟩)).le
  have hL := hd (h.sub hx) (h.sub hy) hw.le
  have ha' : A ≤ (m-lo)*G lo := by
    have hh := intervalIntegral.integral_mono_on hm.1 (g := fun _ => G lo) int'
      intervalIntegrable_const (fun _ hv => hd (h.sub hx) (hs ⟨hv.1,hv.2.trans hm.2⟩) hv.1)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hb' : (hi-m)*G hi ≤ B := by
    have hh := intervalIntegral.integral_mono_on hm.2 (f := fun _ => G hi) intervalIntegrable_const
      int'' (fun _ hv => hd (hs ⟨hm.1.trans hv.1,hv.2⟩) (h.sub hy) hv.2)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hh
  have ht' : 0 < T := by
    have hh := intervalIntegral.integral_mono_on hw.le (f := fun _ => G hi) intervalIntegrable_const
      (int'.trans int'') (fun _ hv => hd (hs hv) (h.sub hy) hv.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    exact (mul_pos (sub_pos.mpr hw) (h.pos _ (h.sub hy))).trans_le hh
  have herr : A ≤ (z+shift G lo hi)*T := by
    have he : shift G lo hi*T = (hi-lo)*(G lo-G hi)/4 := by
      change ((hi-lo)*(G lo-G hi)/(4*T))*T = _
      field_simp
    rw [add_mul,he,← ht]
    unfold m line at ha' hb'
    linarith only [mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hz.2),
      mul_le_mul_of_nonneg_left hb' hz.1,
      mul_nonneg (sq_nonneg (2*z-1)) (mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hL))]
  have hl' : J G F b 2 m - C ≤ drift G F b m * A :=
    (sub_le_sub_left hC _).trans (secant h hd hc hf hn hx hu hm.1).2
  have hr' : drift G F b m * B ≤ D - J G F b 2 m :=
    (secant h hd hc hf hn hu hy hm.2).1.trans (sub_le_sub_right hD _)
  have he : J G F b 2 m * T ≤ C*T+(D-C)*A := by
    rw [← ht]
    linarith only [mul_le_mul_of_nonneg_right hl' hb,mul_le_mul_of_nonneg_right hr' ha]
  apply le_of_mul_le_mul_right _ ht'
  change J G F b 2 m * T ≤ (line z C D + (D-C)*shift G lo hi)*T
  unfold line
  linarith only [he,mul_le_mul_of_nonneg_left herr (sub_nonneg.mpr hCD)]

end Flow
end Sharp.Windows.StripDP.Kernel

