module

public import ProphetSecretary.Proofs.Prices.Ranges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! ran-num.tex, updating the bounds inside a box.
These comparisons are valid on each pass through the loop. -/

namespace Data
variable {u : Data}

theorem V_upper (h : u.ranges) {W : ℝ} (hW : u.w ≤ W) :
    u.V ≤ min 1.93 (high*(1+W)/(2*(1-high))) := by
  refine le_min h.V_le (h.V.2.trans ?_)
  have := h.w_pos.trans_le hW
  have := h.w_pos
  exact div_le_div₀ (by unfold high; positivity)
    (mul_le_mul h.2.1.2 (add_le_add le_rfl hW) (by positivity) (by norm_num [high]))
    (by norm_num [high]) (by linarith [h.2.1.2])

theorem K_test (h : u.ranges) (hs : u.scalars) {D δ q L : ℝ} (hD : D ∈ Icc u.d 1)
    (hδ : δ ∈ Icc 0 (min u.d (1/2))) (hq : q ≤ u.q) (hL : u.l ≤ L)
    (hbad : D*(1-δ)+max D (1/2)*δ^2 < 0.72*q) :
    u.K < δ+L*(D+δ)/2 := by
  have hD₀ := h.d_pos.trans_le hD.1
  have hδ₀ := hδ.1
  have hδ₁ := (le_min_iff.mp hδ.2).2
  have hL₀ := h.l_pos.trans_le hL
  by_contra! hK
  have hm : δ+u.l*(u.d+δ)/2 ≤ δ+L*(D+δ)/2 := by
    have := h.d_pos
    gcongr
    exact hD.1
  have h₀ := hs.2.2.2.2.2.2.2 (hD.1.trans hD.2) δ hδ (hm.trans hK)
  have h₁ : 0.72*q ≤ u.g*u.q :=
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 0.72)).trans
      (mul_le_mul_of_nonneg_right h.2.1.1 u.q_pos.le)
  exact hbad.not_ge (h₁.trans (h₀.trans
    (add_le_add (mul_le_mul_of_nonneg_right hD.1 (by linarith))
      (mul_le_mul_of_nonneg_right (max_le_max hD.1 le_rfl) (sq_nonneg _)))))

theorem Mo_initial (h : u.ranges) (hs : u.scalars) : u.Mo ≤ u.w*u.V := by
  have h₁ := hs.2.2.1.2
  unfold z at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left h.bV h.r.1.le,
    div_nonneg (h.I_nonneg hs) h.g_pos.le]

theorem V_update (h : u.ranges) (hs : u.scalars)
    {q r B D F I : ℝ} (hq : q ∈ Icc 0 u.q) (hr : r ∈ Icc 0 u.r)
    (hB : u.b ≤ B) (hD : u.db ≤ D) (hF : F ∈ Icc u.θ 1) (hI : I ≤ u.I) :
    u.V ≤ (high*(1+q*D+r*B)-(1-F)*I)/(1-high*(1-q-r)) := by
  have hV := h.b_pos.trans_le h.bV
  have hq₀ := hq.1
  have hr₀ := hr.1
  have h₀ : 0 < 1-high*(1-q-r) := by unfold high; linarith
  have h₁ : 0 < 1-u.g*u.z := by
    have hz : u.z < 1 := by linarith [h.z_lt_w,h.w_lt]
    linarith only [h.g_lt_one,mul_lt_mul_of_pos_left hz h.g_pos]
  have hv := (le_div_iff₀ h₁).mp hs.2.2.2.1
  rw [z,w] at hv
  have hd := h.d_pos.trans h.db_bounds.1
  have hp : 0 ≤ 1+u.q*u.db+u.r*u.b+(1-u.q-u.r)*u.V := by
    have hq' := u.q_pos
    have hr' := h.r.1
    have hz : 0 ≤ 1-u.q-u.r := h.z_nonneg
    have hb := h.b_pos
    positivity
  have h₂ : (1-F)*I ≤ (1-u.θ)*u.I :=
    (mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hF.2)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hF.1 _) (h.I_nonneg hs))
  have h₃ : 1+u.q*u.db+u.r*u.b+(1-u.q-u.r)*u.V ≤ 1+q*D+r*B+(1-q-r)*u.V := by
    linarith only [mul_le_mul_of_nonneg_left hD hq₀,mul_le_mul_of_nonneg_left hB hr₀,
      mul_le_mul_of_nonneg_left (h.db_bounds.2.le.trans h.bV) (sub_nonneg.mpr hq.2),
      mul_le_mul_of_nonneg_left h.bV (sub_nonneg.mpr hr.2)]
  rw [le_div_iff₀ h₀]
  linarith only [hv,h₂,mul_le_mul h.2.1.2 h₃ hp (by norm_num [high])]

theorem Mo_update (h : u.ranges) (hs : u.scalars) {W r V B I : ℝ}
    (hW : u.w ≤ W) (hr : r ∈ Icc 0 u.r) (hV : u.V ≤ V)
    (hB : u.b ≤ B) (hI : I ∈ Icc 0 u.I) :
    u.Mo ≤ (W-r)*V+r*B-I/high := by
  have hz : 0 ≤ W-r := sub_nonneg.mpr ((hr.2.trans h.r.2).trans hW)
  have hv := h.b_pos.trans_le h.bV
  have h₀ := div_le_div₀ (h.I_nonneg hs) hI.2 h.g_pos h.2.1.2
  have h₁ := hs.2.2.1.2
  rw [z] at h₁
  linarith only [h₁,h₀,mul_le_mul_of_nonneg_left hV hz,
    mul_le_mul_of_nonneg_left hB hr.1,mul_le_mul_of_nonneg_right hW hv.le,
    mul_le_mul_of_nonneg_left h.bV (sub_nonneg.mpr hr.2)]

theorem K_update (h : u.ranges) (hs : u.scalars) {M t L H V B I : ℝ}
    (hM : u.Mo ≤ M) (ht : t ∈ Ioc 0 (T₀ u.l))
    (hL : u.l ≤ L) (hH : H ∈ Icc u.lb L)
    (hV : u.V ≤ V) (hB : u.b ≤ B) (hI : I ∈ Icc 0 u.I) :
    u.K ≤ min (M/t) (H*V+(L-H)*min B V-I/high) := by
  have hmo := (mul_nonneg h.w_pos.le h.a_pos.le).trans hs.2.2.1.1
  have h₀ := (le_min_iff.mp (le_min_iff.mp hs.2.2.2.2.1.2).2)
  have h₁ := div_le_div₀ (h.I_nonneg hs) hI.2 h.g_pos h.2.1.2
  have h₂ := mul_le_mul_of_nonneg_right hL h.b_pos.le
  have h₃ := mul_le_mul_of_nonneg_right hH.1 (sub_nonneg.mpr h.bV)
  have h₄ := mul_le_mul_of_nonneg_left (le_min hB (h.bV.trans hV)) (sub_nonneg.mpr hH.2)
  have hz : 0 ≤ u.lb := neg_nonneg.mpr
    (Real.log_nonpos (by linarith [h.z_lt_w,h.w_lt]) (sub_le_self 1 h.z_nonneg))
  have h₅ := mul_le_mul_of_nonneg_left hV (hz.trans hH.1)
  exact le_min (h₀.1.trans (div_le_div₀ (hmo.trans hM) hM ht.1 ht.2))
    (by linarith only [h₀.2,h₁,h₂,h₃,h₄,h₅])

end Data
end Sharp.Prices
