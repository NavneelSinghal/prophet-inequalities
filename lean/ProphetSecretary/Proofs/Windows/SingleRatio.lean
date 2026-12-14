module

public import ProphetSecretary.Proofs.Windows.SingleWronskian

/-! Compare the cumulative weights by splitting where their densities cross. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Single
open Percentile Variation

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {D L : Fn} {p : Weights} {g Y : ℝ}

lemma crossing (hx : x ∈ Icc 0 t) (ha : ContinuousOn z (Icc 0 t))
    (hz : ∀ y ∈ Icc 0 t, 0 ≤ z y) (hw : ContinuousOn w (Icc 0 t))
    (hm : AntitoneOn w (Icc 0 t)) (hb : 0 ≤ b)
    (he : w t + b * prim (w*z) t = 1) :
    (1/(1+b*prim z t))*prim z x ≤ prim (w*z) x := by
  let k := 1/(1+b*prim z t)
  have ht := hx.1.trans hx.2
  have h₀ : 0 ≤ prim z t := intervalIntegral.integral_nonneg ht hz
  have h₁ : k + b*(k*prim z t) = 1 := by
    have H : 0 < 1+b*prim z t := by positivity
    unfold k
    field_simp
  have hi := ha.intervalIntegrable_of_Icc (μ := volume) ht
  have hj := (hw.mul ha).intervalIntegrable_of_Icc (μ := volume) ht
  rcases le_or_gt k (w x) with h|h
  · have H := intervalIntegral.integral_mono_on hx.1
      ((subint hi le_rfl hx.1 hx.2).const_mul k) (subint hj le_rfl hx.1 hx.2) (by
        intro y hy
        have hy' : y ∈ Icc 0 t := ⟨hy.1,hy.2.trans hx.2⟩
        exact mul_le_mul_of_nonneg_right (h.trans (hm hy' hx hy.2)) (hz y hy'))
    rw [intervalIntegral.integral_const_mul] at H
    exact H
  · have hl := (hm hx (right_mem_Icc.mpr ht) hx.2).trans_lt h
    have ht' : k * prim z t ≤ prim (w*z) t := by
      by_contra! h'
      linarith [mul_le_mul_of_nonneg_left h'.le hb]
    have H : prim (w*z) t - prim (w*z) x ≤ k*(prim z t - prim z x) := by
      unfold prim
      rw [intervalIntegral.integral_interval_sub_left hj (subint hj le_rfl hx.1 hx.2),
        intervalIntegral.integral_interval_sub_left hi (subint hi le_rfl hx.1 hx.2),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx.2 (subint hj hx.1 hx.2 le_rfl)
        ((subint hi hx.1 hx.2 le_rfl).const_mul k) ?_
      intro y hy
      have hy' : y ∈ Icc 0 t := ⟨hx.1.trans hy.1,hy.2⟩
      exact mul_le_mul_of_nonneg_right ((hm hx hy' hy.1).trans h.le) (hz y hy')
    change k * prim z x ≤ _
    linarith

def area (ρ G : Fn) (t : ℝ) (u : Cut) (x : ℝ) :=
  dens G (ρ t) (u.Y t) (u.Y x) * u.w x

namespace Slice
variable (s : Slice ρ G M t u)
include s

lemma a_cont : ContinuousOn (area ρ G t u) (Icc 0 t) :=
  (s.positive.dens_cont.comp s.state.cont s.ym).mul (s.state.w_cont s.data)

lemma a_nonneg (hx : x ∈ Icc 0 t) : 0 ≤ area ρ G t u x :=
  mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (s.state.pos hx).le

lemma a_total : prim (area ρ G t u) t = mass G (ρ t) (u.Y t) :=
  s.subst_zero (dens G (ρ t) (u.Y t)) (right_mem_Icc.mpr s.ht.1)

end Slice

namespace Joint
variable (j : Joint ρ G M t u D L)
include j

lemma Pcont : ContinuousOn (P ρ G t u D L) (Icc 0 t) := by
  have h := j.acP.continuousOn
  rw [uIcc_of_le j.ht.1] at h
  exact h

lemma quotient_d (hx : x ∈ Ioo 0 t) :
    HasDerivAt (D / Z ρ G t u) ((P ρ G t u D L * area ρ G t u) x) x := by
  have h := (j.Dd hx).div (j.Zd hx) (j.Zpos (Ioo_subset_Icc_self hx)).ne'
  convert h using 1
  dsimp [P,area,dens,Z]
  ring

lemma quotient (hx : x ∈ Icc 0 t) :
    prim (P ρ G t u D L * area ρ G t u) x = D x / Z ρ G t u x := by
  have hc : ContinuousOn (D / Z ρ G t u) (Icc 0 t) :=
    j.Dcont.div j.Zcont fun _ hz => (j.Zpos hz).ne'
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hc.mono sub)
    (fun z hz => j.quotient_d ⟨hz.1,hz.2.trans_le hx.2⟩)
    (((j.Pcont.mul j.a_cont).mono sub).intervalIntegrable_of_Icc hx.1)
  rw [Pi.div_apply,Pi.div_apply,j.Dzero,zero_div,sub_zero] at H
  exact H

lemma D_compare (hx : x ∈ Icc 0 t) :
    ((1/den G (ρ t) (u.Y t))*prim (area ρ G t u) x)*u.w x ≤ D x := by
  have ht := right_mem_Icc.mpr j.ht.1
  have aux : P ρ G t u D L t + ρ t*G (u.Y t)*prim (P ρ G t u D L * area ρ G t u) t = 1 := by
    rw [j.quotient ht,P,Z,zeta_end,j.lin.terminal,div_one]
    ring
  have h := crossing hx j.a_cont (fun _ => j.a_nonneg) j.Pcont j.Panti
    (mul_nonneg j.hb (j.data.range _ j.hy).1.le) aux
  rw [j.quotient hx,j.a_total] at h
  have hk : 0 ≤ (1/den G (ρ t) (u.Y t))*prim (area ρ G t u) x :=
    mul_nonneg (one_div_nonneg.mpr j.positive.den_pos.le)
      (intervalIntegral.integral_nonneg hx.1 fun _ hz => j.a_nonneg ⟨hz.1,hz.2.trans hx.2⟩)
  exact (mul_le_mul_of_nonneg_left (j.slope_le hx) hk).trans ((le_div_iff₀ (j.Zpos hx)).mp h)

end Joint

end Sharp.Windows.Single
