module

public import ProphetSecretary.Proofs.Windows.Variation

/-! Compare the slope of a cut with the slope for a constant score tail. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Single
open Percentile Variation

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {D L : Fn} {p : Weights} {g Y : ℝ}

structure Slice (ρ G : Fn) (M t : ℝ) (u : Cut) : Prop where
  data : Data ρ G M
  state : State ρ G t 0 u

lemma zeta_mono (h : ContinuousOn G unit) (hp : ∀ x ∈ unit, 0 ≤ G x) (hb : 0 ≤ b)
    (hy : Y ∈ unit) : MonotoneOn (ζ G b Y) (Icc 0 Y) := by
  intro x hx y hy' hxy
  unfold ζ
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hb) _
  refine intervalIntegral.integral_mono_interval hxy hy'.2 le_rfl ?_
    ((h.mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hx.2)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact hp _ ⟨hx.1.trans hz.1.le, hz.2.trans hy.2⟩

lemma zeta_cont (h : ContinuousOn G unit) (b : ℝ) (hy : Y ∈ unit) :
    ContinuousOn (ζ G b Y) (Icc 0 Y) := by
  have hc := intervalIntegral.continuousOn_primitive_interval_left
    (a := 0) (b := Y) (μ := volume) (f := G) (by
      rw [uIcc_of_le hy.1]
      exact (h.mono (Icc_subset_Icc le_rfl hy.2)).integrableOn_Icc)
  rw [uIcc_of_le hy.1] at hc
  exact continuousOn_const.sub (continuousOn_const.mul hc)

lemma zeta_le (h : ContinuousOn G unit) (hl : ContinuousOn L unit)
    (hle : ∀ x ∈ unit, L x ≤ G x) (hb : 0 ≤ b) (hy : Y ∈ unit) (hx : x ∈ Icc 0 Y) :
    ζ G b Y x ≤ ζ L b Y x := by
  have sub : Icc x Y ⊆ unit := Icc_subset_Icc hx.1 hy.2
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hx.2
    ((hl.mono sub).intervalIntegrable_of_Icc hx.2) ((h.mono sub).intervalIntegrable_of_Icc hx.2)
    (fun z hz => hle z (sub hz))) hb) _

lemma zeta_end (G : Fn) (b Y : ℝ) : ζ G b Y Y = 1 := by simp [ζ]

lemma zeta_prim (h : ContinuousOn G unit) (hy : Y ∈ unit) (hx : x ∈ Icc 0 Y) (b : ℝ) :
    ζ G b Y x = 1 - b*(prim G Y - prim G x) := by
  have hi := (h.mono (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc
    (μ := volume) hy.1
  rw [ζ,prim,prim,intervalIntegral.integral_interval_sub_left hi (subint hi le_rfl hx.1 hx.2)]

def Z (ρ G : Fn) (t : ℝ) (u : Cut) (x : ℝ) := ζ G (ρ t) (u.Y t) (u.Y x)

namespace Slice
variable (s : Slice ρ G M t u)
include s

lemma ht : t ∈ unit := s.state.slope.time
lemma hy : u.Y t ∈ unit := s.state.maps (right_mem_Icc.mpr s.ht.1)
lemma hb : 0 ≤ ρ t := (s.data.bounds _).1

lemma ym : MapsTo u.Y (Icc 0 t) (Icc 0 (u.Y t)) := fun _ hx =>
  ⟨(s.state.maps hx).1,(s.state.strict s.data).monotoneOn hx (right_mem_Icc.mpr s.ht.1) hx.2⟩

lemma subst (hw : Fn) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    (∫ x in a..b, hw (u.Y x)*u.w x) = ∫ y in u.Y a..u.Y b, hw y := by
  have sub : uIcc a b ⊆ Icc 0 t := by
    rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := hw) (f' := u.w) (s.state.cont.mono sub) ?_ ?_
  · rw [min_eq_left hab, max_eq_right hab]
    exact fun _ hx => s.state.Y_deriv s.data ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
  · rw [min_eq_left hab, max_eq_right hab]
    exact fun _ hx => (s.state.pos ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩).le

lemma subst_zero (hw : Fn) (hx : x ∈ Icc 0 t) :
    (∫ z in (0:ℝ)..x, hw (u.Y z)*u.w z) = ∫ y in (0:ℝ)..u.Y x, hw y := by
  rw [s.subst hw le_rfl hx.1 hx.2,s.state.zero]

lemma slope_le (hx : x ∈ Icc 0 t) : u.w x ≤ Z ρ G t u x := by
  have d := s.data
  have h := s.state
  have hc := h.w_cont d
  have hi : IntervalIntegrable (fun z => rate ρ G u.w z * u.w z) volume 0 t :=
    (d.rate_int h.slope).mul_continuousOn (by rw [uIcc_of_le s.ht.1]; exact hc)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (subint hi le_rfl hx.1 hx.2) (subint hi hx.1 hx.2 le_rfl)
  rw [h.increment d,(d.restrict h hx).2.increment d,h.terminal,neg_zero,exp_zero] at he
  rw [Z,ζ,← s.subst G hx.1 hx.2 le_rfl,← intervalIntegral.integral_const_mul]
  have sub : Icc x t ⊆ Icc 0 t := Icc_subset_Icc hx.1 le_rfl
  have h₁ : ContinuousOn (fun z => ρ t * (G (u.Y z) * u.w z)) (Icc x t) :=
    (continuousOn_const.mul ((d.cont.comp h.cont h.maps).mul hc)).mono sub
  have H := intervalIntegral.integral_mono_on hx.2 (h₁.intervalIntegrable_of_Icc hx.2)
    (subint hi hx.1 hx.2 le_rfl) (by
      intro z hz
      rw [rate,← h.primitive (sub hz),mul_assoc]
      exact mul_le_mul_of_nonneg_right (d.anti hz.2)
        (mul_nonneg (d.range _ (h.maps (sub hz))).1.le (h.pos (sub hz)).le))
  linarith

lemma zpos (hx : x ∈ Icc 0 (u.Y t)) : 0 < ζ G (ρ t) (u.Y t) x := by
  obtain ⟨hz,he⟩ := s.state.inv_spec s.data hx
  exact ((s.state.pos hz).trans_le (s.slope_le hz)).trans_eq (congrArg (ζ G (ρ t) (u.Y t)) he)

lemma Zpos (hx : x ∈ Icc 0 t) : 0 < Z ρ G t u x := s.zpos (s.ym hx)

lemma Zcont : ContinuousOn (Z ρ G t u) (Icc 0 t) :=
  (zeta_cont s.data.cont _ s.hy).comp s.state.cont s.ym

lemma feasible_of_le (h : ContinuousOn p.L unit) (hle : ∀ z ∈ unit, p.L z ≤ G z)
    (hlow : 1-g ≤ u.w 0) : feasible p g t (ρ t) (u.Y t) := by
  have hx := left_mem_Icc.mpr s.ht.1
  have ht := right_mem_Icc.mpr s.ht.1
  have e (z) (hz : z ∈ Icc 0 t) : u.w z ≤ ζ p.L (ρ t) (u.Y t) (u.Y z) :=
    (s.slope_le hz).trans (zeta_le s.data.cont h hle s.hb s.hy (s.ym hz))
  have h₀ := e 0 hx
  rw [s.state.zero, ζ] at h₀
  refine ⟨by rw [s.state.primitive ht]; exact s.state.slope.prim_bounds ht,by linarith,?_⟩
  let F y := 1 / ζ p.L (ρ t) (u.Y t) y
  have hF : ContinuousOn (F ∘ u.Y) (Icc 0 t) :=
    continuousOn_const.div ((zeta_cont h _ s.hy).comp s.state.cont s.ym)
      (fun z hz => ((s.state.pos hz).trans_le (e z hz)).ne')
  change (∫ y in (0:ℝ)..u.Y t, F y) ≤ _
  rw [← s.subst_zero F ht]
  have H := intervalIntegral.integral_mono_on (μ := volume) s.ht.1
    ((hF.mul (s.state.w_cont s.data)).intervalIntegrable_of_Icc s.ht.1)
    (intervalIntegrable_const (c := (1:ℝ))) (by
      intro z hz
      change 1 / ζ p.L (ρ t) (u.Y t) (u.Y z) * u.w z ≤ 1
      rw [one_div,inv_mul_eq_div]
      exact (div_le_one ((s.state.pos hz).trans_le (e z hz))).mpr (e z hz))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at H
  exact H

end Slice

end Sharp.Windows.Single
