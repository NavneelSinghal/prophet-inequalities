module

public import ProphetSecretary.Proofs.FO.DistinguishedCells
public import ProphetSecretary.Proofs.FO.LargeLog

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Large.Constants
open Big

lemma psi_mono {x u : ℝ} (hx : 0 ≤ x) (h : x ≤ u) (hu : u < 1) : psi x ≤ psi u := by
  have pos := sub_pos.mpr (h.trans_lt hu)
  have t := tangent hu (-log (1-x))
  rw [neg_neg,exp_log pos] at t
  have m := mul_le_mul_of_nonpos_right (sub_le_sub_left h 1)
    (log_nonpos pos.le (sub_le_self 1 hx))
  rw [psi]
  linarith only [m,t]

lemma arg_lower (B y : ℕ) :
    theta (B/(scale:ℝ))*(y/(scale:ℝ)) ≤ arg B y/(scale:ℝ) := by
  have h := ceil_lower (B*y) (scale+B) (Nat.add_pos_left (by decide) _)
  rw [Nat.cast_mul,Nat.cast_add] at h
  have s := spos
  rw [theta,show (1+(B:ℝ)/scale) = (scale+B:ℝ)/scale by field_simp]
  have e : (B:ℝ)/(scale:ℝ) / ((scale+B:ℝ)/scale) = B/((scale:ℝ)+B) := by field_simp
  rw [e,div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) s).mpr
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h s.le

lemma cast_sub_ge (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  have h : a ≤ a - b + b := by omega
  exact_mod_cast h

/-- Rounding the activation argument upward increases Ψ, and rounding
the log loss downward also increases the resulting upper estimate. -/
lemma psi_cell {B y : ℕ} (h : arg B y ≤ 940*step) :
    psi (theta (B/(scale:ℝ))*(y/(scale:ℝ))) ≤
      ((arg B y*scale-(scale-arg B y)*loss (arg B y) : ℕ) : ℝ)/(scale:ℝ)^2 := by
  let u := arg B y
  have s := spos
  have hu : u < scale := lt_of_le_of_lt h (by decide)
  have lt : (u:ℝ)/scale < 1 := (div_lt_one s).mpr (by exact_mod_cast hu)
  apply (psi_mono (by unfold theta; positivity) (arg_lower B y) lt).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (cast_sub_ge (u*scale) ((scale-u)*loss u)) (sq_nonneg _))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hu.le]
  have e := (loss_bounds (x := u) h).1
  apply (le_div_iff₀ (pow_pos s 2)).mpr
  have b := mul_le_mul_of_nonneg_left e
    (sub_nonneg.mpr (show (u:ℝ) ≤ scale from by exact_mod_cast hu.le))
  rw [psi]
  change ((u:ℝ)/scale + (1-u/(scale:ℝ))*log (1-u/(scale:ℝ)))*_ ≤ _
  field_simp at b ⊢
  linarith only [b]

lemma Kcell_upper {B : ℕ} {l r : Node} (h : arg B l.y ≤ 940*step) :
    ((r.x-l.x:ℕ) : ℝ)/scale * intercept (B/(scale:ℝ)) (l.y/(scale:ℝ)) ≤
      (Kcell B l r : ℝ)/one := by
  unfold intercept
  have s := spos
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (psi_cell h) (by positivity : 0 ≤ 1+(B:ℝ)/scale))
    (by positivity : 0 ≤ ((r.x-l.x:ℕ):ℝ)/scale)).trans
  rw [Kcell,one_eq]
  simp only [Nat.cast_mul,Nat.cast_add]
  apply le_of_eq
  field_simp

variable {N : ℕ → Node} {B c : ℕ} {g : Polygon}

lemma K_upper (hx : ∀ i ≤ g.m, g.x i = (N i).x/(scale:ℝ))
    (h : cellsCheck N B g.m = true) (hc : 0 < c) (hc' : c ≤ scale) :
    interceptInt (stepScore g N B c h hc hc').score (B/(scale:ℝ)) ≤
      (sumCells N (Kcell B) g.m : ℝ)/one := by
  let s := stepScore g N B c h hc hc'
  change interceptInt s.score s.B ≤ _
  rw [s.intercept_eq,sumCells_eq,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hm := Finset.mem_range.mp hi
  rw [width_cast hx hm]
  exact Kcell_upper (cell_ok h hm).2.2.1

end Sharp.FO.Large.Constants
