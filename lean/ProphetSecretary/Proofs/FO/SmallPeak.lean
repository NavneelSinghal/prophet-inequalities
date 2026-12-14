module

public import ProphetSecretary.Proofs.FO.SmallTaylor

/-! Scale the upper bound for R₀ in the cells and the unbounded column,
free-order.tex:1964–1967 and 1985–1988. -/
@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Small
open Loss
variable {j : ℕ} {z : ℝ}

lemma N_real : (0:ℝ) < N := by norm_num [N]
lemma S_real : (0:ℝ) < S := by norm_num [S]

lemma grid_mono : StrictMono grid.x := by
  intro i j h
  rw [grid_val,grid_val]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) N_real

lemma grid_N : grid.x N = 1 := by rw [grid_val,div_self N_real.ne']

lemma grid_last : grid.x last = 16 := by norm_num [grid_val,N,last]

lemma peak_bound (hj : j < last) (hz : z ∈ grid.cell j) :
    z * exp (-z) ≤ grid.x (if j < N then j+1 else j) *
      exp (-(grid.x (if j < N then j+1 else j))) := by
  split
  · next h =>
      have hh := hz.2 hj
      have hh' : grid.x (j+1) ≤ 1 := (grid_mono.monotone h).trans_eq grid_N
      exact peak_left (hh.trans hh') hh' hh
  · next h =>
      have hh : 1 ≤ grid.x j := grid_N.symm.trans_le (grid_mono.monotone (le_of_not_gt h))
      exact peak_right hh (hh.trans hz.1) hz.1

lemma factor_at (i : ℕ) :
    factor (min (0.1*grid.x i) 1) =
    let m : ℝ := ((10*N:ℕ):ℝ)
    let v : ℝ := ((min i (10*N):ℕ):ℝ)
    (3*m^2 + 2*v*m + v^2)/(6*m^2) := by
  dsimp only
  have hn := N_real
  have he : min (0.1*grid.x i) 1 = ((min i (10*N):ℕ):ℝ) / (10*N) := by
    rw [grid_val,Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat,← min_div_div_right (by positivity : 0 ≤ (10:ℝ)*N)]
    rw [div_self (by positivity)]
    congr 1
    ring
  rw [he,factor,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

lemma rowR_bound (hj : j < last) (hz : z ∈ grid.cell j) (hz' : 0 < z) :
    S*R z ≤ (rowR j : ℝ) := by
  let m := 10*N
  let h := if j < N then j+1 else j
  let v := min (j+1) m
  have hn := N_real
  have hs := S_real
  have hm : 0 < m := by norm_num [m,N]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hf := factor_mono (show (0:ℝ) ≤ min (0.1*z) 1 by positivity)
    (min_le_min (mul_le_mul_of_nonneg_left (hz.2 hj) (by norm_num : (0:ℝ) ≤ 0.1)) le_rfl)
  have he : S*(z*exp (-z)) ≤ grid.x h*(expHi h:ℝ) := by
    have hu := mul_le_mul_of_nonneg_left (peak_bound hj hz) hs.le
    have hv := mul_le_mul_of_nonneg_left (exp_bounds h).2 (grid_nn h)
    change S*(z*exp (-z)) ≤ S*(grid.x h * exp (-(grid.x h))) at hu
    linarith
  rw [R,← mul_assoc]
  refine (mul_le_mul he hf (factor_nn (by positivity)) (mul_nonneg (grid_nn h)
    (Nat.cast_nonneg _))).trans ?_
  rw [factor_at,grid_val]
  have hv := ceilDiv_bound (h*expHi h*(3*m^2+2*v*m+v^2)) (N*6*m^2) (by
    have : 0 < N := by decide
    positivity)
  change ((h*expHi h*(3*m^2+2*v*m+v^2):ℕ):ℝ) ≤ (rowR j:ℝ)*((N*6*m^2:ℕ):ℝ) at hv
  push_cast at hv
  dsimp only
  change (h:ℝ)/N*expHi h*((3*(m:ℝ)^2 + 2*v*m+(v:ℝ)^2)/(6*(m:ℝ)^2)) ≤ _
  field_simp
  linarith only [hv]

lemma tail_bound (hz : z ∈ grid.cell last) : S*R z ≤ 16*(expHi last:ℝ) := by
  have hh : 16 ≤ z := grid_last.symm.trans_le hz.1
  have hh' := peak_right (show (16:ℝ) ∈ Ici 1 by norm_num) (by exact (show 1 ≤ z by linarith)) hh
  have ht := (R_le (show 0 ≤ z by linarith)).trans hh'
  have he := (exp_bounds last).2
  rw [grid_last] at he
  linarith [mul_le_mul_of_nonneg_left ht S_real.le]

end Sharp.FO.Small
