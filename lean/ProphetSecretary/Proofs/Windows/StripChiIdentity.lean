module

public import ProphetSecretary.WindowGrid
public import ProphetSecretary.Proofs.Windows.SingleAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two nonnegative terms of win:kernel, with the density on
the left and right intervals independently replaced by lower bounds. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Sharp.Windows.StripDP.Chi
open Single

variable {a : Test} {g Y v lo hi l r c x y : ℝ} {G F f H : Fn}

structure Moments where
  A : ℝ
  B : ℝ

def moments (f H : Fn) (x y : ℝ) : Moments :=
  ⟨∫ z in x..y, f z, ∫ z in x..y, f z * H z⟩

def Moments.gap (p : Moments) (h : ℝ) := p.A*h-p.B
def Moments.cross (p q : Moments) := p.A*q.B-p.B*q.A

theorem gap_int (hf : IntervalIntegrable f volume x y)
    (hh : ContinuousOn H (uIcc x y)) (d : ℝ) :
    (moments f H x y).gap d = ∫ z in x..y, f z * (d-H z) := by
  simp only [Moments.gap,moments,mul_sub]
  rw [intervalIntegral.integral_sub (hf.mul_const _) (hf.mul_continuousOn hh),
    intervalIntegral.integral_mul_const]

def left (a : Test) (G : Fn) (Y v : ℝ) := moments (dens G 1 Y) a.p.H 0 v
def right (a : Test) (G : Fn) (Y v : ℝ) := moments (dens G 1 Y) a.p.H v Y

theorem identity (ha : a.p.valid g) (hp : Positive G 1 Y) (hv : v ∈ Icc 0 Y) :
    a.kernel G Y v * den G 1 Y =
      (left a G Y v).gap (a.p.H Y) + G Y*(left a G Y v).cross (right a G Y v) := by
  have hc := (H_cont ha).mono hp.sub
  have hd := hp.dens_cont
  have hs : Icc (0:ℝ) v ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hv.2
  have ht : Icc v Y ⊆ Icc 0 Y := Icc_subset_Icc hv.1 le_rfl
  have he : a.kernel G Y v = (left a G Y v).gap (K a.p G 1 Y) := by
    rw [Test.kernel,ite_eq_left hv.2,left,gap_int
      ((hd.mono hs).intervalIntegrable_of_Icc hv.1)
      (by rw [uIcc_of_le hv.1]; exact hc.mono hs)]
    apply intervalIntegral.integral_congr
    intro z _
    unfold dens; ring
  have hm : mass G 1 Y = (left a G Y v).A+(right a G Y v).A :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hd.mono hs).intervalIntegrable_of_Icc hv.1)
      ((hd.mono ht).intervalIntegrable_of_Icc hv.2)).symm
  have hn : moment a.p G 1 Y = (left a G Y v).B+(right a G Y v).B := by
    have hh : ContinuousOn (fun z => dens G 1 Y z * a.p.H z) (Icc 0 Y) := hd.mul hc
    refine Eq.trans ?_ (intervalIntegral.integral_add_adjacent_intervals
      ((hh.mono hs).intervalIntegrable_of_Icc hv.1)
      ((hh.mono ht).intervalIntegrable_of_Icc hv.2)).symm
    apply intervalIntegral.integral_congr
    intro z _
    unfold dens; ring
  have hk : K a.p G 1 Y * den G 1 Y = a.p.H Y + 1*G Y*moment a.p G 1 Y :=
    div_mul_cancel₀ _ hp.den_pos.ne'
  rw [he,Moments.gap,sub_mul,mul_assoc,hk,hn,den,hm]
  unfold Moments.gap Moments.cross
  ring

theorem good_left (ha : a.p.valid g) (hp : Positive G 1 Y)
    (hv : v ∈ Icc 0 Y) (hx : x ∈ Icc v Y) :
    0 ≤ (left a G Y v).gap (a.p.H x) := by
  have hs : Icc 0 v ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hv.2
  rw [left,gap_int ((hp.dens_cont.mono hs).intervalIntegrable_of_Icc hv.1)
      (by rw [uIcc_of_le hv.1]; exact (H_cont ha).mono (hs.trans hp.sub))]
  exact intervalIntegral.integral_nonneg hv.1 fun _ hz =>
    mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sub_nonneg.mpr (H_mono ha
      (hp.sub (hs hz)) (hp.sub ⟨hv.1.trans hx.1,hx.2⟩) (hz.2.trans hx.1)))

theorem good_right (ha : a.p.valid g) (hp : Positive G 1 Y) (hv : v ∈ Icc 0 Y) :
    0 ≤ -(right a G Y v).gap (a.p.H v) := by
  have hs : Icc v Y ⊆ Icc 0 Y := Icc_subset_Icc hv.1 le_rfl
  rw [right,gap_int ((hp.dens_cont.mono hs).intervalIntegrable_of_Icc hv.2)
      (by rw [uIcc_of_le hv.2]; exact (H_cont ha).mono (hs.trans hp.sub)),← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg hv.2 fun _ hz =>
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (sq_nonneg _))
      (sub_nonpos.mpr (H_mono ha (hp.sub hv) (hp.sub (hs hz)) hz.1)))

theorem cross_eq (p q : Moments) (h : ℝ) :
    p.cross q = p.A*(-q.gap h)+p.gap h*q.A := by
  unfold Moments.cross Moments.gap; ring

theorem mass_left (a : Test) (G : Fn) (hv : 0 ≤ v) : 0 ≤ (left a G Y v).A :=
  intervalIntegral.integral_nonneg hv fun _ _ => one_div_nonneg.mpr (sq_nonneg _)

theorem mass_right (a : Test) (G : Fn) (hv : v ≤ Y) : 0 ≤ (right a G Y v).A :=
  intervalIntegral.integral_nonneg hv fun _ _ => one_div_nonneg.mpr (sq_nonneg _)

theorem good_cross (ha : a.p.valid g) (hp : Positive G 1 Y) (hv : v ∈ Icc 0 Y) :
    0 ≤ (left a G Y v).cross (right a G Y v) := by
  rw [cross_eq _ _ (a.p.H v)]
  exact add_nonneg (mul_nonneg (mass_left a G hv.1) (good_right ha hp hv))
    (mul_nonneg (good_left ha hp hv (left_mem_Icc.mpr hv.2)) (mass_right a G hv.2))

theorem nonneg (ha : a.p.valid g) (hp : Positive G 1 Y) (hv : 0 ≤ v) :
    0 ≤ a.kernel G Y v := by
  by_cases hh : v ≤ Y
  · have hs : v ∈ Icc 0 Y := ⟨hv,hh⟩
    apply nonneg_of_mul_nonneg_left _ hp.den_pos
    rw [identity ha hp hs]
    exact add_nonneg (good_left ha hp hs (right_mem_Icc.mpr hh))
      (mul_nonneg (hp.pos _ hp.hy).le (good_cross ha hp hs))
  · simp [Test.kernel,hh]

end Sharp.Windows.StripDP.Chi

