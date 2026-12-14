module

public import ProphetSecretary.Proofs.IID.UpperRank
public import ProphetSecretary.Proofs.IID.UpperODE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common affine substitution for the prophet integral and the two
Bellman gains. Rank runs in the opposite direction to the local reward
polynomial, introducing the minus sign in the substitution. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Upper

def localIntegral (F : ℝ → ℝ → ℝ) (l r : ℕ) (f : Coeffs) :=
  mass l r * ∫ t in (0:ℝ)..1, F (axis l - mass l r*t) (piece f t)

private theorem substitute (F : ℝ → ℝ → ℝ) {l r : ℕ} {f : Coeffs}
    (hl : l ≤ r) (hr : r ≤ size) (h : axis r < axis l)
    (he : EqOn reward (onPiece l r f) (Icc (axis r) (axis l))) :
    (∫ z in axis r..axis l, F z (reward z)) = localIntegral F l r f := by
  have hw : 0 < mass l r := (length hl hr) ▸ sub_pos.mpr h
  have hg := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1)
    (fun z => F z (onPiece l r f z)) (-mass l r) (axis l)
  simp only [mul_zero,add_zero,mul_one,smul_eq_mul,neg_mul,← sub_eq_add_neg] at hg
  rw [show axis l - mass l r = axis r by linarith only [length hl hr],
    intervalIntegral.integral_symm (axis r) (axis l), neg_inj] at hg
  refine (intervalIntegral.integral_congr (g := fun z => F z (onPiece l r f z)) ?_).trans ?_
  · rw [uIcc_of_le h.le]
    exact fun z hz => congrArg (F z) (he hz)
  rw [← hg,localIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [onPiece]
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ hw.ne']

theorem decompose (F : ℝ → ℝ → ℝ)
    (hi : Integrable (fun z => F z (stream.x z)) stream.ranks) :
    (∫ z, F z (stream.x z) ∂stream.ranks) = localIntegral F 0 e₁ q0 +
      localIntegral F e₁ e₂ q1 + localIntegral F e₂ size q2 := by
  have ha := order.1
  have hb := order.2.1
  have hc := order.2.2
  have hint {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ lam) :
      IntervalIntegrable (fun z => F z (reward z)) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).mpr
      (IntegrableOn.mono_set (show IntegrableOn (fun z => F z (reward z))
        (Ioo 0 lam) volume from hi) (Ioo_subset_Ioo hx hy))
  have p := substitute F (by decide : 0 ≤ e₁) (by decide : e₁ ≤ size)
    (by rw [axis_zero]; exact hc) reward_eq₀
  have q := substitute F (by decide : e₁ ≤ e₂) (by decide : e₂ ≤ size) hb reward_eq₁
  have r := substitute F (by decide : e₂ ≤ size) le_rfl (by rw [axis_end]; exact ha) reward_eq₂
  rw [axis_zero] at p
  rw [axis_end] at r
  change (∫ z in Ioo 0 lam, F z (reward z)) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le rate_pos.le,
    ← p, ← q, ← r, add_comm _ (∫ z in (0:ℝ)..axis e₂, F z (reward z)),
    add_comm (∫ z in axis e₁..lam, F z (reward z)) _]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hint ha.le hb.le hc.le) (hint (ha.trans hb).le hc.le le_rfl),
    intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl ha.le (hb.trans hc).le) (hint ha.le (hb.trans hc).le le_rfl)]

private theorem weighted_part (l r : ℕ) (f : Coeffs) :
    localIntegral (fun z y => Ranked.win z*y) l r f = part l r f := by
  unfold localIntegral part weighted
  rw [mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Ranked.win]
  rw [neg_sub,sub_eq_neg_add,exp_add,mul_assoc]
  rfl

theorem stream_prophet : 1 + stream.game.P = Pstar := by
  rw [Ranked.prophet_value,decompose (fun z y => Ranked.win z*y) stream.win_weight_integrable,
    weighted_part,weighted_part,weighted_part]
  have h : discount 0 = exp (-lam) := by change exp (-axis 0) = _; rw [axis_zero]
  change 1 + (exp (-lam)*d + _) = _
  rw [Pstar,h]
  ring

def gainPiece (l r : ℕ) (f : Coeffs) (s y : ℝ) :=
  mass l r * ∫ z in (0:ℝ)..1, pos (s*piece f z-y)

theorem stream_gain (s y : ℝ) :
    Ranked.BellmanODE.gain stream s y = gainPiece 0 e₁ q0 s y +
      gainPiece e₁ e₂ q1 s y + gainPiece e₂ size q2 s y :=
  decompose (fun _ x => pos (s*x-y)) (Ranked.BellmanODE.gain_int stream s y)

end Sharp.IID.Upper
