module

public import ProphetSecretary.Proofs.IID.LPJackpot
public import ProphetSecretary.Proofs.IID.LPQuantile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! ps/finite-horizons.tex, “Rational linear programs and algebraicity”.
Normalization and the two quantitative inequalities of Proposition prop:lp. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}


theorem U_identity (μ : Law) (d : ℝ) (j : ℕ) :
    ((j:ℝ)+2) * U μ d (j+1) =
      ((j:ℝ)+1)*step μ (U μ d j) + max d (V μ (j+1)) := by
  rw [U, mul_div_cancel₀ _ (by positivity)]

theorem U_mono (hμ : Offer μ) (d : ℝ) : Monotone (U μ d) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j with
  | zero =>
    have h := U_identity μ d 0
    rw [U, Nat.cast_zero] at h
    rw [show U μ d 0 = d from rfl]
    linarith [le_step hμ d, le_max_left d (V μ 1)]
  | succ j ih =>
    have hv : V μ (j+1) ≤ V μ (j+1+1) := le_step hμ _
    have h1 := mul_le_mul_of_nonneg_left (step_mono hμ ih) (show (0:ℝ) ≤ j+1 by positivity)
    have h2 := max_le_max (le_refl d) hv
    have h3 := U_identity μ d (j+1)
    rw [Nat.cast_succ] at h3
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < j+3 by positivity)
    linarith [U_identity μ d j, le_step hμ (U μ d (j+1))]

theorem V_le_U (hμ : Offer μ) (hd : 0 ≤ d) (j : ℕ) : V μ j ≤ U μ d j := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    have h : V μ (j+1) ≤ step μ (U μ d j) := step_mono hμ ih
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < j+2 by positivity)
    linarith [U_identity μ d j, le_max_right d (V μ (j+1)),
      mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ j+1 by positivity)]

theorem V_nonnegative (hμ : Offer μ) (j : ℕ) : 0 ≤ V μ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (le_step hμ _)

variable {m : ℝ}

/-- Divide all reward levels, the excess, and the original continuation
values by the online value. This avoids any assumption that the optimizing
instance exists. -/
theorem normalized_feasible (hn : 1 ≤ n) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hμ : Offer μ) (hm : 0 < m) (hm' : U μ d n = m) :
    ∃ p : LP K, p.feasible n ∧
      p.objective n = (n*(step μ m-m) + P (empirical (quantile (K:=K) μ m)) d n) / m := by
  let y := quantile (K:=K) μ m
  let y' : Fin K → ℝ := fun i => y i / m
  have hy : Monotone y := quantile_mono μ hm.le K
  have hy' : Monotone y' := fun i j h => div_le_div_of_nonneg_right (hy h) hm.le
  obtain ⟨k,hk,hcut⟩ := list_cut hy' (d/m)
  let p : LP K := ⟨y', k, d/m, (step μ m-m)/m, fun j => V μ j / m, fun j => U μ d j / m⟩
  have hu (j : ℕ) (hj : j ≤ n) : U μ d j ∈ Icc 0 m :=
    ⟨U_nonneg j hd μ, (U_mono hμ d hj).trans_eq hm'⟩
  have hv (j : ℕ) (hj : j ≤ n) : V μ j ∈ Icc 0 m :=
    ⟨V_nonnegative hμ j, (V_le_U hμ hd j).trans (hu j hj).2⟩
  have hi {x : ℝ} (hx : x ∈ Icc 0 m) : x/m ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 hm.le, (div_le_one hm).mpr hx.2⟩
  have hstep {z : ℝ} (hz : z ∈ Icc 0 m) : p.update (z/m) ≤ step μ z/m := by
    have he : p.update (z/m) = (step μ m-m + step (empirical y) z)/m := by
      simp only [p, LP.update, y', max_div_div_right hm.le, step, empirical_integral]
      rw [← Finset.sum_div, div_right_comm, add_div]
    rw [he]
    exact div_le_div_of_nonneg_right (quantile_step hμ hm.le hK hz) hm.le
  have hp : p.feasible n := by
    refine ⟨hk, hi ⟨sub_nonneg.mpr (le_step hμ m),?_⟩, hi (hu 0 (Nat.zero_le _)), hy',
      fun i => ⟨hi (quantile_mem μ hm.le i), ?_, fun h => ((hcut i).mpr h).le⟩, ?_, rfl, ?_, ?_⟩
    · have h1 : step μ 0 ≤ m := (hv 1 hn).2
      linarith [step_add hμ hm.le]
    · intro h
      exact le_of_not_gt (fun h' => h.not_ge ((hcut i).mp h'))
    · simp [p,V]
    · exact (hi (hu n le_rfl)).2
    · intro j hj
      refine ⟨hstep (hv j hj.le), ?_⟩
      change ((j:ℝ)+1)*p.update (U μ d j/m) + max (d/m) (V μ (j+1)/m) ≤
        ((j:ℝ)+2)*(U μ d (j+1)/m)
      refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (hstep (hu j hj.le))
        (by positivity)) _) ?_
      rw [max_div_div_right hm.le, ← mul_div_assoc, ← add_div, ← mul_div_assoc, U_identity]
  refine ⟨p,hp,?_⟩
  rw [empirical_objective p hK hn hp, empirical_max hK hn hy'
    (fun i => (hi (quantile_mem μ hm.le i)).1) (div_nonneg hd hm.le),
    empirical_max hK hn hy (fun i => (quantile_mem μ hm.le i).1) hd]
  simp only [p,y',y,max_div_div_right hm.le, ← mul_div_assoc, ← Finset.sum_div, ← add_div]

theorem inv_le_omega_add (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    (cn n)⁻¹ ≤ Ω n K + (n:ℝ)/K := by
  have hΩ : 0 < Ω n K + (n:ℝ)/K :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (one_le_omega n K hn hK)) (by positivity)
  rw [← inv_le_inv₀ hΩ (inv_pos.mpr (cn_pos _)), inv_inv]
  apply lower_cn
  intro d hd μ hμ
  rcases (U_nonneg n hd μ).eq_or_lt with h0 | h0
  · have hp : P μ d n ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (cn_pos n)
      exact (cn_mul_P_le hd hμ n).trans_eq h0.symm
    exact (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hΩ).le hp).trans_eq h0
  obtain ⟨p,hp,he⟩ := normalized_feasible hn hK hd hμ h0 rfl
  have h := objective_le_omega p hn hK hp
  rw [he, div_le_iff₀ h0] at h
  have hdm : d ≤ U μ d n := U_mono hμ d (Nat.zero_le n)
  rw [inv_mul_le_iff₀ hΩ, add_mul]
  exact (quantile_prophet hμ h0.le hK ⟨hd,hdm⟩ n).trans (add_le_add_left h _)

/-- Both quantitative conclusions of ps/finite-horizons.tex, Proposition prop:lp. -/
theorem lp_bounds (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Ω n K ≤ (cn n)⁻¹ ∧ (cn n)⁻¹ ≤ Ω n K + (n:ℝ)/K :=
  ⟨omega_le_inv n K hn hK, inv_le_omega_add n K hn hK⟩

end Sharp.IID.Finite
