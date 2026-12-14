module

public import ProphetSecretary.Proofs.Prices.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! Bounds at a single price. Each argument of a monotonicity lemma
can be rounded outwards independently. -/

namespace Grid
variable {u : Data}
def sig (x M Q : ℝ) := 2*pos (x-M)/(1+Q)

theorem sig_lower {x X M Q : ℝ} (hx : X ≤ min x u.a) (hM : u.Mo ≤ M)
    (hQ : u.q ≤ Q) :
    sig X M Q ≤ 2*pos (min x u.a-u.Mo)/(1+u.q) := by
  have := u.q_pos
  unfold sig pos
  gcongr

theorem sig_first {x X M Q : ℝ} (hx : X ≤ min x u.a) (hM : u.Mo ≤ M)
    (hQ : u.q ≤ Q) : sig X M Q ≤ u.σ x :=
  (sig_lower hx hM hQ).trans (le_add_of_nonneg_right (le_max_right _ _))

theorem sig_second {x a Y M Q : ℝ} (ha : a ≤ u.a) (hx : u.a ≤ x)
    (hY : Y-a ≤ x-u.a) (hM : u.Mo ≤ M) (hQ : u.q ≤ Q) :
    sig a M Q + pos (Y-max a M) ≤ u.σ x := by
  refine add_le_add (sig_lower (le_min (ha.trans hx) ha) hM hQ) ?_
  unfold pos
  apply max_le_max
  · have hm := le_max_left a M
    have hm' := le_max_right a M
    rcases max_choice u.a u.Mo with h | h <;> rw [h] <;> linarith
  · exact le_rfl

def hden (u : Data) := exp (-u.l/2)*(1+u.l^2/32)
theorem hden_pos (u : Data) : 0 < hden u := by unfold hden; positivity

theorem hden_lower {l L : ℝ} (hl : l ∈ Icc 0 u.l) (hL : u.l ≤ L) :
    exp (-L/2)*(1+l^2/32) ≤ hden u := by
  have := hl.1
  unfold hden
  gcongr
  exact hl.2

theorem rem_upper {l a K : ℝ} (h : u.ranges) (ha : a ∈ Icc 0 u.a)
    (hl : l ≤ u.l) (hK : u.K ≤ K) : u.K-u.l*u.a ≤ pos (K-l*a) :=
  (sub_le_sub hK (mul_le_mul hl ha.2 ha.1 h.l_pos.le)).trans (le_max_left _ _)

def jump₁ (A X s L N V a : ℝ) :=
  L*pos (A-X/2-s)+N+min (L*N/2) (L^2/2*pos ((V-a)/4-s))

theorem jump_first {x X A a s L N V : ℝ} (h : u.ranges) (hs : u.scalars)
    (hx : x ≤ u.a) (hX : X ≤ x) (hA : u.a ≤ A) (ha : a ≤ u.a)
    (hσ : s ≤ u.σ x) (hL : u.l ≤ L) (hN : u.K-u.l*u.a ≤ N) (hV : u.V ≤ V) :
    u.denLoss x (u.σ x) ≤ jump₁ A X s L N V a := by
  have hl := h.l_pos
  have hl' := hl.trans_le hL
  have hn := sub_nonneg.mpr hs.2.2.2.2.1.1
  have hn' := hn.trans hN
  simp only [Data.denLoss, ite_eq_left hx, jump₁, pos]
  gcongr

def jump₂ (A s L N H : ℝ) := (L*pos (A/2-H*s)+N)/H

theorem jump_second {x A s L N H : ℝ} (h : u.ranges) (hs : u.scalars)
    (hx : u.a < x) (hA : u.a ≤ A) (hσ : s ∈ Icc 0 (u.σ x)) (hL : u.l ≤ L)
    (hN : u.K-u.l*u.a ≤ N) (hH : H ∈ Ioc 0 (hden u)) :
    u.denLoss x (u.σ x) ≤ jump₂ A s L N H := by
  have hl := h.l_pos.trans_le hL
  have hn := sub_nonneg.mpr hs.2.2.2.2.1.1
  have hn' := hn.trans hN
  have hh := hH.1
  have hs₀ := hσ.1
  have hh' := hden_pos u
  simp only [Data.denLoss, ite_eq_right hx.not_ge, jump₂]
  change (u.l * pos (u.a / 2 - hden u * u.σ x) + (u.K-u.l*u.a)) / hden u ≤ _
  unfold pos
  gcongr
  all_goals first | exact hσ.2 | exact hH.2

def cubic (y : ℝ) := y+y^2/2+y^3/6

theorem cubic_le_exp {y : ℝ} (hy : 0 ≤ y) : 1+cubic y ≤ exp y := by
  have he := Real.sum_le_exp_of_nonneg hy 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  unfold cubic
  linarith

theorem gain_lower {x y v : ℝ} (hy : y ∈ Icc 0 (u.l*u.σ x)) (hv : v ∈ Icc 0 (cubic y)) :
    v/(1+v) ≤ 1-exp (-u.l*u.σ x) := by
  have he : 1+v ≤ exp (u.l*u.σ x) :=
    (add_le_add le_rfl hv.2).trans ((cubic_le_exp hy.1).trans (exp_le_exp.mpr hy.2))
  have hv' := hv.1
  have he' := one_div_le_one_div_of_le (by positivity) he
  rw [neg_mul, exp_neg, ← one_div]
  refine le_trans ?_ (sub_le_sub_left he' 1)
  field_simp
  linarith

theorem phi_lower {x r e : ℝ} (hr : pos (x-u.a) ≤ r)
    (he : e ∈ Ioc 0 (T₀ u.l*u.σ x)) :
    pos (1-r/e)^2 ≤ u.φ x (u.σ x) := by
  have hs : u.σ x ≠ 0 := by
    intro hz
    have := he.1.trans_le he.2
    rw [hz,mul_zero] at this
    exact this.false
  simp only [Data.φ, ite_eq_right hs, pos]
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max (sub_le_sub_left (div_le_div₀ ((le_max_right _ _).trans hr) hr he.1 he.2) _) le_rfl

theorem density_lower {x q J φ e : ℝ} (h : u.ranges)
    (hq : q ∈ Icc 0 u.q) (hJ : u.denLoss x (u.σ x) ≤ J)
    (hφ : φ ∈ Icc 0 (u.φ x (u.σ x))) (he : e ∈ Icc 0 (1-exp (-u.l*u.σ x))) :
    q*pos (1-J)*(1+φ*e/2) ≤ u.density u.σ x := by
  have h₀ := hq.1
  have h₁ := hφ.1
  have h₂ := he.1
  have h₃ := (Data.φ_bounds h (u.σ_nonneg x) x).1
  have h₄ := u.q_pos
  have h₅ := h₂.trans he.2
  unfold Data.density pos
  gcongr
  all_goals first | exact hq.2 | exact hφ.2 | exact he.2

end Grid
end Sharp.Prices
