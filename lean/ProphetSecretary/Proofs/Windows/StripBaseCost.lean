module

public import ProphetSecretary.Proofs.Windows.StripHorizontal
import all ProphetSecretary.Proofs.Windows.StripMesh
import ProphetSecretary.Proofs.Windows.VariationCost
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The base cost in inputs/secretary/windows/verify.cpp. The two profiles interpolate
between adjacent knots. The weights on a cell are used for both ends of
its trapezoid, so the values of the step functions at jumps are irrelevant. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.Windows.Strip.BaseCost
open StripDP

variable {a : Test} {W χ C : ℕ → ℝ} {i : ℕ}

structure Mesh (a : Test) (W χ : ℕ → ℝ) : Prop where
  U : ∀ i < a.m, ∀ z ∈ Icc (0:ℝ) 1,
    a.p.U (line z (a.t i) (a.t (i+1))) = line z (a.p.U (a.t i)) (a.p.U (a.t (i+1)))
  L : ∀ i < a.m, ∀ z ∈ Icc (0:ℝ) 1,
    a.p.L (line z (a.t i) (a.t (i+1))) = line z (a.p.L (a.t i)) (a.p.L (a.t (i+1)))
  step : ∀ i < a.m, ∀ y ∈ Ioo (a.t i) (a.t (i+1)), a.p.W y = W i ∧ a.p.χ y = χ i

def value (a : Test) (W χ C : ℕ → ℝ) (i : ℕ) :=
  a.p.U (a.t i) + a.p.U (a.t (i+1)) + W i*(C i+C (i+1)) -
    χ i*(a.p.U (a.t i)+a.p.U (a.t (i+1))-a.p.L (a.t i)-a.p.L (a.t (i+1)))

private def cost (a : Test) (y : ℝ) :=
  1/a.p.U y - 1/a.g + (1-y+y*log y)

private def integrand (a : Test) (y : ℝ) :=
  a.p.U y + a.p.W y * cost a y - a.p.χ y*(a.p.U y-a.p.L y)

private lemma u_pos (h : Grid.Valid a) {y : ℝ} (hy : y ∈ unit) : 0 < a.p.U y :=
  (h.L hy).trans_le (h.valid.2.2.2.2.2.2.2.2.2.1 _ hy).2

private lemma int (h : Grid.Valid a) : IntervalIntegrable (integrand a) volume 0 1 := by
  have hp := h.hp
  have hχ : Grid.Reg a.p.χ := by
    refine ⟨hp.2.2.2.2.2.1.2.aemeasurable,1,fun x hx => ?_⟩
    have hh := (hp.2.2.2.2.2.2.2.2.2.1 x hx).1
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hD : Continuous (fun y : ℝ => 1-y+y*log y) :=
    (continuous_const.sub continuous_id').add continuous_mul_log
  have hc : ContinuousOn (cost a) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((continuousOn_const.div hp.2.1.1 (fun _ hx => (u_pos h hx).ne')).sub
      continuousOn_const).add hD.continuousOn
  exact ((Grid.Reg.of_cont hp.2.1.1).int.add
    ((Variation.W_int hp).mul_continuousOn hc)).sub
      (hχ.mul (Grid.Reg.of_cont (hp.2.1.1.sub hp.1.1))).int

private lemma trapezoid {f : Fn} {x y P Q : ℝ} (hxy : x < y)
    (hi : IntervalIntegrable f volume x y)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, f (line z x y) ≤ line z P Q) :
    (∫ t in x..y, f t) ≤ (y-x)*(P+Q)/2 := by
  have hd := sub_pos.mpr hxy
  have hs : Continuous (fun t => (t-x)*((Q-P)/(y-x))) :=
    (continuous_id'.sub continuous_const).mul continuous_const
  have ht := intervalIntegral.integral_mono_on_of_le_Ioo hxy.le hi
    ((intervalIntegrable_const (c := P)).add (hs.intervalIntegrable _ _))
  refine (ht ?_).trans_eq ?_
  · intro t ht
    let z := (t-x)/(y-x)
    have hz : z ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr ht.1) hd,(div_lt_one hd).mpr (sub_lt_sub_right ht.2 x)⟩
    have he : line z x y = t := by unfold z line; field_simp; ring
    have hh := h z hz
    rw [he] at hh
    exact hh.trans_eq (by unfold z line; ring)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const, smul_eq_mul,smul_eq_mul]
  field_simp
  ring

private lemma cost_le (h : Grid.Valid a) (hm : Mesh a W χ)
    (hc : ∀ j ≤ a.m, cost a (a.t j) ≤ C j)
    (hi : i < a.m) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    cost a (line z (a.t i) (a.t (i+1))) ≤ line z (C i) (C (i+1)) := by
  have hx := h.t_unit hi.le
  have hy := h.t_unit hi
  have hv := Kernel.Mesh.inverse_line (u_pos h hx) (u_pos h hy) hz
  have hl := convexOn_mul_log.2 (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1)
    (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hl
  refine le_trans ?_ (Kernel.line_le hz (hc _ hi.le) (hc _ hi))
  unfold cost
  rw [hm.U i hi z hz]
  unfold line at hv ⊢
  linarith only [hv,hl]

private lemma cell (h : Grid.Valid a) (hm : Mesh a W χ)
    (hc : ∀ j ≤ a.m, cost a (a.t j) ≤ C j) (hi : i < a.m) :
    (∫ y in a.t i..a.t (i+1), integrand a y) ≤ value a W χ C i/(2*a.m) := by
  let E (j : ℕ) := a.p.U (a.t j) + W i*C j - χ i*(a.p.U (a.t j)-a.p.L (a.t j))
  have hxy := h.t_mono (Nat.lt_succ_self i)
  have hi' := Variation.subint (int h) (h.t_unit hi.le).1 hxy.le (h.t_unit hi).2
  refine (trapezoid (P := E i) (Q := E (i+1)) hxy hi' ?_).trans_eq ?_
  · intro z hz
    have hz' := Ioo_subset_Icc_self hz
    have hy : line z (a.t i) (a.t (i+1)) ∈ Ioo (a.t i) (a.t (i+1)) := by
      unfold line
      constructor <;> linarith only [mul_pos hz.1 (sub_pos.mpr hxy),
        mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hxy)]
    obtain ⟨hw,hχ⟩ := hm.step i hi _ hy
    have hn : 0 ≤ W i := (h.hp.2.2.2.2.2.2.2.2.2.1 _
      (h.cell hi (Ioo_subset_Icc_self hy))).2.1.1.trans_eq hw
    unfold integrand
    rw [hw,hχ,hm.U i hi z hz',hm.L i hi z hz']
    refine (sub_le_sub (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (cost_le h hm hc hi hz') hn)) le_rfl).trans_eq ?_
    unfold E line
    ring
  rw [h.width]
  unfold E value
  ring

theorem bound (ha : a.valid) (hm : Mesh a W χ)
    (hc : ∀ j ≤ a.m, 1/a.p.U (a.t j) - 1/a.g + (1-a.t j+a.t j*log (a.t j)) ≤ C j) :
    a.baseCost ≤ (∑ i ∈ Finset.range a.m, value a W χ C i)/(2*a.m) := by
  have h : Grid.Valid a := ⟨ha⟩
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := a.t) (n := a.m)
    (fun i hi => Variation.subint (int h) (h.t_unit hi.le).1
      (h.t_mono.monotone (Nat.le_succ i)) (h.t_unit hi).2)
  rw [Grid.t_zero,h.t_end] at hs
  change (∫ y in (0:ℝ)..1, integrand a y) ≤ _
  rw [← hs,Finset.sum_div]
  exact Finset.sum_le_sum fun _ hi => cell h hm hc (Finset.mem_range.mp hi)

def endpoint (a : Test) (R : ℕ → ℝ) (i : ℕ) :=
  1-a.t i+R i+1/a.p.U (a.t i)-1/a.g

theorem bound4000 (ha : a.valid) (hn : a.m = 4000) (hm : Mesh a W χ)
    {R : ℕ → ℝ} (hr : ∀ i ≤ 4000, a.t i * log (a.t i) ≤ R i) :
    a.baseCost ≤ (∑ i ∈ Finset.range 4000, value a W χ (endpoint a R) i)/8000 := by
  have hc : ∀ i ≤ a.m, 1/a.p.U (a.t i) - 1/a.g +
      (1-a.t i+a.t i*log (a.t i)) ≤ endpoint a R i := by
    intro i hi
    unfold endpoint
    linarith only [hr i (hi.trans_eq hn)]
  have he : (2:ℝ)*a.m = 8000 := by rw [hn]; norm_num
  have hb := bound ha hm hc
  rw [he,hn] at hb
  exact hb

end Sharp.Windows.Strip.BaseCost
