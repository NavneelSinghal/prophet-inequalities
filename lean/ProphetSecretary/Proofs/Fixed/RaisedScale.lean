module

public import ProphetSecretary.Proofs.Fixed.RankQuantile
public import ProphetSecretary.Proofs.Fixed.CopyAdjustmentTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale for the raised stream in fix.tex. Substitute G = d/u before
applying the intermediate value theorem to the remaining scalar equation. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
namespace Sharp.Fixed

namespace Raised

variable {F : Reduction} {a z G : ℝ}

def cost (F : Reduction) (x : ℝ) :=
  1 + ∫ y, max (y-F.d) x ∂F.logTotal

theorem excess_int (h : F.base) (x : ℝ) :
    Integrable (fun y => max (y-F.d) x) F.logTotal := by
  have := Copy.total_finite h
  exact ((Copy.Adjust.total_int h).sub (integrable_const _)).sup (integrable_const _)

theorem cost_bound (h : F.base) (x y : ℝ) :
    cost F x ≤ cost F y + F.l * |x-y| := by
  have := Copy.total_finite h
  have hi := excess_int h y
  have he : F.l * |x-y| = ∫ _ : ℝ, |x-y| ∂F.logTotal := by
    rw [integral_const,smul_eq_mul,Copy.total_mass h]
  rw [cost,cost,add_assoc,he,← integral_add hi (integrable_const _)]
  refine add_le_add le_rfl (integral_mono (excess_int h x) (hi.add (integrable_const _)) ?_)
  intro r
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    ((sub_le_iff_le_add'.mp (le_abs_self (x-y))).trans
      (add_le_add (le_max_right _ _) le_rfl))

theorem cost_cont (h : F.base) : Continuous (cost F) := by
  suffices hh : LipschitzWith ⟨F.l,(Gain.l_pos h).le⟩ (cost F) from hh.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add']
  refine ⟨?_,cost_bound h x y⟩
  have he := cost_bound h y x
  rw [abs_sub_comm y x] at he
  exact he

theorem cost_raw (h : F.base) (hp : F.linearPlan) : cost F 0 = F.G := by
  rw [cost,hp.2]
  congr 1
  apply integral_congr_ae
  filter_upwards [Rank.total_gt h] with y hy
  exact max_eq_left (sub_nonneg.mpr hy.le)

theorem cost_ge (h : F.base) (hp : F.linearPlan) (x : ℝ) : F.G ≤ cost F x := by
  have := Copy.total_finite h
  rw [hp.2,cost]
  refine add_le_add le_rfl (integral_mono ?_ (excess_int h x) (fun _ => le_max_left _ _))
  exact (Copy.Adjust.total_int h).sub (integrable_const _)

theorem u_pos (h : F.base) (ha : a ∈ Icc 0.5 0.64) : 0 < u F.l a := by
  have hl := Gain.l_pos h
  exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hl
    ((by norm_num : (0:ℝ) < 0.5).trans_le ha.1)))) hl

theorem u_mono (h : F.base) : Monotone (u F.l) := by
  have hl := Gain.l_pos h
  exact fun _ _ hle => div_le_div_of_nonneg_right (sub_le_sub
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hl.le)) le_rfl) hl.le

theorem scale_bounds (h : F.base) (hl : F.l ∈ Icc 0.04 0.455)
    (ha : a ∈ Icc 0.5 0.64) (hz : z ≤ 1) (hd : 0.72*exp (-F.l) ≤ F.d)
    (ht : ∀ᵐ y ∂F.logTotal, y-F.d ≤ Hcap F.l F.d)
    (he : F.d = G*u F.l a) (hc : G = cost F (G*z)) :
    scale F.l a z G ∧ Hcap F.l F.d ≤ cap F.l a z := by
  have := Copy.total_finite h
  have hlp := Gain.l_pos h
  have hp : 0 < 1-F.l*z := sub_pos.mpr ((mul_le_of_le_one_right hlp.le hz).trans_lt
    (hl.2.trans_lt (by norm_num)))
  have hmin : 1 + F.l*(G*z) ≤ G := by
    have hh := integral_mono (μ := F.logTotal) (integrable_const (G*z))
      (excess_int h (G*z)) (fun _ => le_max_right _ _)
    rw [integral_const,smul_eq_mul,Copy.total_mass h] at hh
    exact (add_le_add le_rfl hh).trans_eq hc.symm
  have hG : 1/(1-F.l*z) ≤ G := by
    rw [div_le_iff₀ hp]
    linarith only [hmin]
  have hd' : max (0.72*exp (-F.l)) (u F.l a/(1-F.l*z)) ≤ F.d := by
    refine max_le hd ?_
    rw [he,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hG) (u_pos h ha).le
  have hcap : Hcap F.l F.d ≤ cap F.l a z := by
    unfold cap Hcap
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 0.277)) _)
      (by unfold success; linarith only [exp_pos (-F.l)])
  refine ⟨⟨he ▸ hd',hG,?_⟩,hcap⟩
  let m := max (cap F.l a z) (G*z)
  have hmax : G ≤ 1 + F.l*m := by
    have hh := integral_mono_ae (excess_int h (G*z)) (integrable_const m)
      (ht.mono fun _ hy => max_le_max (hy.trans hcap) le_rfl)
    rw [integral_const,smul_eq_mul,Copy.total_mass h] at hh
    exact hc.trans_le (add_le_add le_rfl hh)
  rcases le_total (G*z) (cap F.l a z) with hh|hh
  · rw [show m = _ from max_eq_left hh] at hmax
    exact le_max_of_le_right hmax
  · rw [show m = _ from max_eq_right hh] at hmax
    apply le_max_of_le_left
    rw [le_div_iff₀ hp]
    linarith only [hmax]

end Raised

open Raised in
theorem raised_scale {F : Reduction} (h : F.base) (hp : F.linearPlan)
    (hl : F.l ∈ Icc 0.04 0.455) (ha : F.a ∈ Icc 0.565 0.64)
    (hd : 0.72*exp (-F.l) ≤ F.d) (hc : F.bounded (Hcap F.l F.d))
    (ht : ∀ᵐ y ∂F.logTotal, y-F.d ≤ Hcap F.l F.d)
    (hZ : ∃ Z : ℝ → ℝ, ContinuousOn Z (Icc 0.5 0.64) ∧
      (∀ a ∈ Icc 0.5 0.64, reference F.l a (Z a) ∧ Z a ≤ 1) ∧
      u F.l 0.5 < u F.l 0.565*(1-F.l*Z 0.5)) :
    ∃ a z G, centralRange F.l a ∧ reference F.l a z ∧ scale F.l a z G ∧
      F.d = G*u F.l a ∧ G = 1 + ∫ y, max (y-F.d) (G*z) ∂F.logTotal ∧
      F.bounded (cap F.l a z) := by
  obtain ⟨Z,hcont,hz,hleft⟩ := hZ
  let g (a : ℝ) := F.d / u F.l a
  let f (a : ℝ) := g a - cost F (g a * Z a)
  have hg (a : ℝ) (ha : a ∈ Icc 0.5 0.64) : F.d = g a * u F.l a :=
    (div_mul_cancel₀ _ (u_pos h ha).ne').symm
  have cg : ContinuousOn g (Icc 0.5 0.64) :=
    continuousOn_const.div (show Continuous (u F.l) by unfold u; fun_prop).continuousOn
      fun _ ha => (u_pos h ha).ne'
  have cf : ContinuousOn f (Icc 0.5 0.64) :=
    cg.sub ((cost_cont h).comp_continuousOn (cg.mul hcont))
  have hmid : (0.5:ℝ) ≤ 0.64 := by norm_num
  have h₀ := left_mem_Icc.mpr hmid
  have h₁ := right_mem_Icc.mpr hmid
  have hraw : F.d = F.G*u F.l F.a := h.2.2.2.2.2.2.2.2.2.1
  have hpos : 0 < F.G := zero_lt_one.trans_le h.2.2.2.2.2.2.2.2.1
  have hup : f 0.64 ≤ 0 := by
    refine sub_nonpos.mpr (le_trans ?_ (cost_ge h hp _))
    apply (div_le_iff₀ (u_pos h h₁)).mpr
    exact hraw.trans_le (mul_le_mul_of_nonneg_left (u_mono h ha.2) hpos.le)
  have hlo : 0 ≤ f 0.5 := by
    have hz' := hz _ h₀
    have hden : 0 < 1-F.l*Z 0.5 := sub_pos.mpr
      ((mul_le_of_le_one_right (Gain.l_pos h).le hz'.2).trans_lt (hl.2.trans_lt (by norm_num)))
    have hh : F.G ≤ g 0.5*(1-F.l*Z 0.5) := by
      apply le_of_mul_le_mul_right _ (u_pos h h₀)
      calc
        F.G*u F.l 0.5 ≤ F.G*(u F.l 0.565*(1-F.l*Z 0.5)) :=
          mul_le_mul_of_nonneg_left hleft.le hpos.le
        _ = F.G*u F.l 0.565*(1-F.l*Z 0.5) := by ring
        _ ≤ F.d*(1-F.l*Z 0.5) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (u_mono h ha.1) hpos.le).trans_eq hraw.symm) hden.le
        _ = g 0.5*(1-F.l*Z 0.5)*u F.l 0.5 := by
          rw [hg _ h₀]
          ring
    have hg' : 0 < g 0.5 := div_pos h.2.2.2.2.2.1 (u_pos h h₀)
    have hle := cost_bound h (g 0.5*Z 0.5) 0
    rw [cost_raw h hp,sub_zero,abs_of_pos (mul_pos hg' hz'.1.1)] at hle
    exact sub_nonneg.mpr (hle.trans (by linarith only [hh]))
  obtain ⟨a,ha',he⟩ := intermediate_value_Icc' hmid cf (show (0:ℝ) ∈ Icc _ _ from ⟨hup,hlo⟩)
  have hz' := hz a ha'
  have hcost : g a = cost F (g a*Z a) := sub_eq_zero.mp he
  obtain ⟨hs,hcap⟩ := scale_bounds h hl ha' hz'.2 hd ht (hg a ha') hcost
  refine ⟨a,Z a,g a,⟨hl,ha'⟩,hz'.1,hs,hg a ha',hcost,?_⟩
  exact fun i hi => (hc i hi).mono fun _ hy => hy.trans hcap

end Sharp.Fixed
