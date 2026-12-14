module

public import ProphetSecretary.Proofs.Windows.SingleAverage

/-! Work in the score coordinate x, writing D = φ(Y(x)) and L = φ'(Y(x)).
The combination Z L − π G(Y(x)) D is nonincreasing by cancellation.
This is the Wronskian comparison of win:single in first-order form. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Single
open Percentile Variation

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {D L : Fn} {p : Weights} {g Y : ℝ}

lemma in_open (t : ℝ) : ∀ᵐ x ∂volume.restrict (Icc 0 t), x ∈ Ioo 0 t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ioo

lemma ac_of_deriv (ht : 0 ≤ t) (hf : ContinuousOn w (Icc 0 t))
    (hz : ContinuousOn z (Icc 0 t)) (hd : ∀ x ∈ Ioo 0 t, HasDerivAt w (z x) x) :
    AbsolutelyContinuousOnInterval w 0 t := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => w 0) 0 t :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hi := hz.intervalIntegrable_of_Icc (μ := volume) ht
  apply (hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))).congr
  rw [uIcc_of_le ht]
  intro x hx
  rw [Pi.add_apply,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf.mono (Icc_subset_Icc le_rfl hx.2)) (fun y hy => hd y ⟨hy.1,hy.2.trans_le hx.2⟩)
    (subint hi le_rfl hx.1 hx.2)]
  ring

lemma anti_of_ac (ht : 0 ≤ t) (h : AbsolutelyContinuousOnInterval w 0 t)
    (hd : ∀ᵐ x ∂volume.restrict (Icc 0 t), deriv w x ≤ 0) : AntitoneOn w (Icc 0 t) := by
  intro x hx y hy hxy
  have sub := Icc_subset_Icc hx.1 hy.2
  have he := (h.mono (c := x) (d := y) (by rw [uIcc_of_le hxy,uIcc_of_le ht]; exact sub))
    |>.integral_deriv_eq_sub
  rw [← sub_nonpos,← he,← neg_nonneg,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg_of_ae_restrict hxy
    (Eventually.mono (ae_mono (Measure.restrict_mono sub le_rfl) hd) fun _ hz => neg_nonneg.mpr hz)

lemma lip_ac {K : NNReal} (ht : 0 ≤ t) (h : LipschitzOnWith K w (Icc 0 t)) :
    AbsolutelyContinuousOnInterval w 0 t := by
  rw [← uIcc_of_le ht] at h
  exact h.absolutelyContinuousOnInterval

structure Joint (ρ G : Fn) (M t : ℝ) (u : Cut) (D L : Fn) : Prop extends Slice ρ G M t u where
  lin : Linearized ρ G t u D L
  acL : AbsolutelyContinuousOnInterval L 0 t
  lip : ∃ K, LipschitzOnWith K G unit

def P (ρ G : Fn) (t : ℝ) (u : Cut) (D L : Fn) (x : ℝ) :=
  Z ρ G t u x * L x - ρ t * G (u.Y x) * D x

namespace Slice
variable (s : Slice ρ G M t u)
include s

lemma positive : Positive G (ρ t) (u.Y t) :=
  ⟨s.data.cont,s.hb,s.hy,fun _ hz => (s.data.range _ hz).1,fun _ => s.zpos⟩

lemma acY : AbsolutelyContinuousOnInterval u.Y 0 t :=
  lip_ac s.ht.1 (s.state.bound.lip zero_le_one)

lemma Zd (hx : x ∈ Ioo 0 t) :
    HasDerivAt (Z ρ G t u) (ρ t * (G (u.Y x)*u.w x)) x := by
  have hx' := s.state.interior_map s.data hx
  have hx'' : u.Y x ∈ Ioo (0:ℝ) 1 := ⟨hx'.1,hx'.2.trans_le s.hy.2⟩
  have h := (prim_deriv zero_le_one s.data.cont hx'').comp x (s.state.Y_deriv s.data hx)
  have he := ((h.const_sub (prim G (u.Y t))).const_mul (ρ t)).const_sub 1
  rw [mul_neg,neg_neg] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
  exact zeta_prim s.data.cont s.hy (s.ym hz) _

lemma acZ : AbsolutelyContinuousOnInterval (Z ρ G t u) 0 t :=
  ac_of_deriv s.ht.1 s.Zcont (continuousOn_const.mul
    ((s.data.cont.comp s.state.cont s.state.maps).mul (s.state.w_cont s.data))) (fun _ => s.Zd)

end Slice

namespace Joint
variable (j : Joint ρ G M t u D L)
include j

lemma Dint : IntervalIntegrable (fun x => L x * u.w x) volume 0 t :=
  (j.lin.cont.mul (j.state.w_cont j.data)).intervalIntegrable_of_Icc j.ht.1

lemma Dcont : ContinuousOn D (Icc 0 t) := by
  have h := intervalIntegral.continuousOn_primitive_interval (integrable_uIcc j.Dint j.ht.1)
  rw [uIcc_of_le j.ht.1] at h
  exact h.congr (fun _ hx => j.lin.primitive _ hx)

lemma Dd (hx : x ∈ Ioo 0 t) : HasDerivAt D (L x * u.w x) x := by
  apply (prim_deriv j.ht.1 (j.lin.cont.mul (j.state.w_cont j.data)) hx).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
  exact j.lin.primitive z hz

lemma Dlow (hx : x ∈ Icc 0 t) : u.Y x ≤ D x := by
  rw [j.lin.primitive x hx,j.state.primitive hx]
  refine intervalIntegral.integral_mono_on hx.1 (subint j.state.slope.int le_rfl hx.1 hx.2)
    (subint j.Dint le_rfl hx.1 hx.2) ?_
  intro z hz
  have hz' : z ∈ Icc 0 t := ⟨hz.1,hz.2.trans hx.2⟩
  exact le_mul_of_one_le_left (j.state.pos hz').le
    (j.lin.terminal.ge.trans (j.lin.anti hz' (right_mem_Icc.mpr j.ht.1) hz'.2))

lemma Dzero : D 0 = 0 := by
  rw [j.lin.primitive _ (left_mem_Icc.mpr j.ht.1),intervalIntegral.integral_same]

lemma acD : AbsolutelyContinuousOnInterval D 0 t :=
  ac_of_deriv j.ht.1 j.Dcont (j.lin.cont.mul (j.state.w_cont j.data)) (fun _ => j.Dd)

lemma acP : AbsolutelyContinuousOnInterval (P ρ G t u D L) 0 t := by
  have hc := j.lip.choose_spec.comp_absolutelyContinuousOnInterval
    (g := u.Y) (by rw [uIcc_of_le j.ht.1]; exact j.state.maps) j.acY
  exact (j.acZ.mul j.acL).sub ((hc.const_mul (ρ t)).mul j.acD)

lemma Panti : AntitoneOn (P ρ G t u D L) (Icc 0 t) := by
  apply anti_of_ac j.ht.1 j.acP
  filter_upwards [j.state.pull j.data (lip_deriv j.lip.choose_spec),in_open t,
    ae_restrict_of_ae j.lin.derivative] with x hG hx hL
  have h := ((j.Zd hx).mul (hL hx)).sub
    (((hG.comp x (j.state.Y_deriv j.data hx)).const_mul (ρ t)).mul (j.Dd hx))
  have hx' := Ioo_subset_Icc_self hx
  have hd : deriv G (u.Y x) ≤ 0 := by
    have H := j.data.dec.derivWithin_nonpos (x := u.Y x)
    rwa [unit,hG.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ (j.state.maps hx'))] at H
  have h₀ : 0 ≤ Z ρ G t u x * ρ x - ρ t * u.w x :=
    sub_nonneg.mpr (by
      rw [mul_comm (ρ t)]
      exact mul_le_mul (j.slope_le hx') (j.data.anti hx'.2) j.hb (j.Zpos hx').le)
  have he : deriv (P ρ G t u D L) x =
      (Z ρ G t u x * ρ x - ρ t * u.w x) * deriv G (u.Y x) * D x := by
    refine h.deriv.trans ?_
    dsimp [integrand]
    ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₀ hd)
    ((j.state.maps hx').1.trans (j.Dlow hx'))

end Joint

end Sharp.Windows.Single
