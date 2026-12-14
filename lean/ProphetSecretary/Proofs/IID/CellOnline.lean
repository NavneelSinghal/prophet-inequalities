module

public import ProphetSecretary.Proofs.IID.CellLaw
public import ProphetSecretary.Proofs.IID.CellODE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.Cell
open Sharp.IID.Finite
open scoped Ranked

private theorem v_nn (μ : Law) (k : ℕ) : 0 ≤ V μ k := by
  induction k with
  | zero => exact le_rfl
  | succ _ ih => exact step_nonneg μ ih

variable (I : Ranked) (he : I.equations I.V I.W) {t : ℝ} (ht : 0 < t)
include he ht

/-- After taking the deterministic offer out, every full cell provides one step. -/
theorem v_cells (n : ℕ) (hn : (n:ℝ)*t ≤ 1) :
    V (law I t) n ≤ I.V (n*t) := by
  induction n with
  | zero => simp [V,he.1]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    have hu : V (law I t) k ≤ I.V (k*t) := ih ((le_add_of_nonneg_right ht.le).trans hn)
    have h0 := v_nn (law I t) k
    rw [V]
    refine (step_mono (offer_law I ht) hu).trans ?_
    rw [law_step I ht (h0.trans hu)]
    exact v_step I he (by positivity) ht hn

/-- The factor c allows for the reduced weight of histories that still have
a pending deterministic offer. At the left endpoint the ordinary marks
carry the full time weight a, which is at least c. -/
theorem pending_step {a c u : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hu : 0 ≤ u)
    (hw : c*u ≤ I.W a) (hb : a+t ≤ 1) :
    c*step (law I t) u + (t*f (I.rate*t))*max I.d (I.V a) ≤ I.W (a+t) := by
  have hx : Integrable I.x I.ranks := I.finite
  have hI : c * (∫ z, max (I.x z) u ∂I.ranks) ≤
      ∫ z, max (a*I.x z) (I.W a) ∂I.ranks := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((hx.sup (integrable_const u)).const_mul c)
      ((hx.const_mul a).sup (integrable_const _)) ?_
    filter_upwards [I.higher] with z hz
    change c*max (I.x z) u ≤ max (a*I.x z) (I.W a)
    rw [mul_max_of_nonneg _ _ hc]
    exact max_le_max (mul_le_mul_of_nonneg_right hca (I.hd.trans hz.le)) hw
  refine le_trans ?_ (w_step I he (hc.trans hca) ht hb)
  rw [law_step I ht hu]
  have h₁ := mul_le_mul_of_nonneg_left hw (exp_pos (-(I.rate*t))).le
  have h₂ := mul_le_mul_of_nonneg_left hI (weight_pos I ht).le
  linarith only [h₁,h₂]

theorem w_cells (n : ℕ) (hn : ((n:ℝ)+1)*t ≤ 1) :
    ((n:ℝ)+1)*t*f (I.rate*t)*U (law I t) I.d n ≤ I.W (((n:ℝ)+1)*t) := by
  induction n with
  | zero =>
    have h := pending_step I he ht (a := 0) (c := 0) (u := 0) le_rfl le_rfl le_rfl
      (by simp [he.2.1]) (by simpa using hn)
    simp only [zero_mul,zero_add] at h
    simpa [U] using (mul_le_mul_of_nonneg_left (le_max_left I.d (I.V 0))
      (weight_pos I ht).le).trans h
  | succ k ih =>
    rw [Nat.cast_succ, add_mul ((k:ℝ)+1), one_mul] at hn ⊢
    let a := ((k:ℝ)+1)*t
    have ha : 0 ≤ a := by unfold a; positivity
    have ha' : a ≤ 1 := (le_add_of_nonneg_right ht.le).trans hn
    have hc := mul_nonneg ha (f_pos (mul_pos I.hr ht)).le
    have hca := mul_le_of_le_one_right ha (f_le_one (mul_pos I.hr ht))
    have h := pending_step I he ht hc hca (U_nonneg k I.hd _) (ih ha') hn
    have hv : V (law I t) (k+1) ≤ I.V a := by
      simpa only [Nat.cast_succ] using v_cells I he ht (k+1) (by simpa using ha')
    refine le_trans ?_ h
    refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (max_le_max (le_refl _) hv) (weight_pos I ht).le))
    apply le_of_eq
    rw [U]
    dsimp [a]
    field_simp
    ring

theorem online_bound (hv : I.game.V = I.U 1) (n : ℕ) (hn : ((n:ℝ)+1)*t = 1) :
    f (I.rate*t) * U (law I t) I.d n ≤ I.game.V := by
  rw [hv]
  simpa only [hn,one_mul,Ranked.W] using w_cells I he ht n hn.le

end Sharp.IID.Cell
