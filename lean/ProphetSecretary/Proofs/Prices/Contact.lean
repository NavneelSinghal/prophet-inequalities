module

public import ProphetSecretary.Proofs.Prices.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! ran-num.tex, the two lower bounds on the mass at d and the test
at a. The parameters g, G and h' here refer to gap endpoints. -/

namespace Data
variable {u : Data}

theorem mass_polynomial_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    x^2*(1-x/3) ≤ y^2*(1-y/3) := by
  have hp : 0 ≤ 3*(x+y)-(x^2+x*y+y^2) := by nlinarith [sq_nonneg (x-y)]
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hp]

theorem contact_mass (h : u.ranges) (ht : u.trials) {a V G : ℝ}
    (ha : a ∈ Icc 0 u.a) (hV : u.V ≤ V) (hG : u.a-u.d ≤ G) :
    (1-high)*a^2*(1-a/3)/((2+0.44*(V-1))*high*G) ≤ u.p := by
  have ha₂ : u.a ≤ 2 := by linarith [h.ab, h.bV, h.V_le]
  have hg := h.g_pos
  have hd := sub_pos.mpr h.da
  have hv : 0 < 1+0.22*(u.V-1) := by linarith [h.V.1]
  have hc := sub_pos.mpr h.g_lt_one
  have hn : (1-high)*a^2*(1-a/3) ≤ (1-u.g)*u.a^2*(1-u.a/3) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul (sub_le_sub_left h.2.1.2 _) (mass_polynomial_mono ha.1 ha.2 ha₂)
      (mul_nonneg (sq_nonneg _) (by linarith [ha.2])) hc.le
  refine le_trans ?_ ht.1
  apply div_le_div₀ (mul_nonneg (by positivity) (by linarith)) hn (by positivity)
  have hc' := hg.trans_le h.2.1.2
  have hG' := hd.trans_le hG
  rw [show 2*u.g*(u.a-u.d)*(1+0.22*(u.V-1)) =
    (2+0.44*(u.V-1))*u.g*(u.a-u.d) by ring]
  have hv' : 0 < 2+0.44*(u.V-1) := by linarith
  have hv'' : 0 < 2+0.44*(V-1) := by linarith
  gcongr
  exact h.2.1.2

theorem contact_density (h : u.ranges) (hd : u.densities) {g B ρ t : ℝ}
    (hg : g ∈ Ioc 0 (u.a-u.d)) (hB : u.db-u.d ≤ B)
    (ht : t ∈ Icc 0 (T₀ u.l)) (hρ : 0 ≤ ρ)
    (hl : ∀ x ∈ Ioo u.d u.a, ρ ≤ u.density u.σ x) :
    pos (1 - B/(g+g*sqrt (t*ρ))) ≤ u.p := by
  have hm := (hd _ u.σ_lowerTime).2.2 ρ hρ
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hl))
  have hg₀ := hg.1
  have hB₀ := (sub_pos.mpr h.db_bounds.1).trans_le hB
  refine max_le (le_trans ?_ hm) h.p.1.le
  apply sub_le_sub_left
  apply div_le_div₀ hB₀.le hB (by positivity)
  rw [← mul_one_add]
  have ha := sub_pos.mpr h.da
  gcongr
  all_goals first | exact hg.2 | exact ht.2

theorem σa_le (h : u.ranges) (hs : u.scalars) : u.σ u.a ≤ u.a := by
  have hm := hs.2.2.1.1
  unfold w at hm
  have hq := u.q_pos
  have hq' : u.q ≤ 1 := sub_nonneg.mp h.w_pos.le
  have ha := h.a_pos
  have hx : pos (u.a-u.Mo) ≤ u.q*u.a := max_le (by linarith) (by positivity)
  have hx' : pos (u.a-max u.a u.Mo) = 0 := max_eq_right (sub_nonpos.mpr (le_max_left _ _))
  rw [σ, min_self, hx', add_zero, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hq' ha.le]

theorem Z_lower (h : u.ranges) (hs : u.scalars) {q a s : ℝ}
    (hq : q ∈ Icc 0 u.q) (ha : a ≤ u.a) (hs' : s ≤ u.σ u.a) :
    (q*a+(1-q)*s/6)/(1+q) ≤ u.Z := by
  have hq₀ := hq.1
  have hq₁ : 0 ≤ 1-q := h.w_pos.le.trans (sub_le_sub_left hq.2 1)
  have hq₂ := u.q_pos
  unfold Z
  calc
    _ ≤ (q*u.a+(1-q)*u.σ u.a/6)/(1+q) := by gcongr
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 ≤ u.a-u.σ u.a/3 := by linarith [σa_le h hs,h.a_pos]
      linarith only [mul_nonneg (sub_nonneg.mpr hq.2) hp]

theorem Z_trial (h : u.ranges) (ht : u.trials) {q p Z G X : ℝ}
    (hq : q ∈ Icc 0 u.q) (hp : p ∈ Icc 0 u.p)
    (hZ : Z ≤ u.Z) (hG : u.a-u.d ≤ G) (hX : u.a-u.db ≤ X) (hZG : G < Z) :
    0.72*p*q*(Z-G) ≤ 2*Z*pos X^2 := by
  have hg := h.g_pos
  have hp₀ := hp.1
  have hq₀ := hq.1
  have hp₁ := h.p.1
  have hq₁ := u.q_pos
  have hG₀ := (sub_pos.mpr h.da).trans_le hG
  have hZ₀ := hG₀.trans hZG
  have hZ₁ := hZ₀.trans_le hZ
  have hc : 0.72*p*q ≤ u.g*u.p*u.q := by
    gcongr
    all_goals first | exact h.2.1.1 | exact hp.2 | exact hq.2
  have hL : u.Z*(Z-G) ≤ Z*(u.Z-(u.a-u.d)) := by
    linarith only [mul_le_mul hZ hG (sub_pos.mpr h.da).le hZ₁.le]
  have hR : pos (u.a-u.db)^2 ≤ pos X^2 := by unfold pos; gcongr
  apply le_of_mul_le_mul_left _ hZ₁
  calc
    _ = (0.72*p*q)*(u.Z*(Z-G)) := by ring
    _ ≤ (u.g*u.p*u.q)*(Z*(u.Z-(u.a-u.d))) :=
      mul_le_mul hc hL (mul_nonneg hZ₁.le (sub_nonneg.mpr hZG.le)) (by positivity)
    _ = Z*(u.g*u.p*u.q*(u.Z-(u.a-u.d))) := by ring
    _ ≤ Z*(2*u.Z*pos (u.a-u.db)^2) := mul_le_mul_of_nonneg_left ht.2.1 hZ₀.le
    _ ≤ Z*(2*u.Z*pos X^2) := by gcongr
    _ = _ := by ring

end Data
end Sharp.Prices
