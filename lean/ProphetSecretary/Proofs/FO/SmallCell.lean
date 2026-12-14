module

public import ProphetSecretary.Proofs.FO.SmallPeak

/-! The cell maxima from the supplement small.py. The exponential chosen for
the second summand of the numerator depends on its sign. Truncation of a
negative lower bound to zero uses D ≥ 0 (free-order.tex:1968–1988). -/
@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Small
open Loss

lemma gap_eq (k h : ℕ) :
    S*D (grid.x k) (grid.x h) =
    ((N:ℝ)*(S*exp (-(grid.x h))) + ((h:ℝ)-(k+N:ℝ))*(S*exp (-(grid.x k)))) / h := by
  rw [D,grid_val,grid_val]
  have hn := N_real
  rw [div_div_eq_mul_div]
  field_simp
  ring

lemma gapAt_bound (k h : ℕ) (hh : 0 < h) :
    (gapAt k h:ℝ) ≤ S*D (grid.x k) (grid.x h) := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hp : 0 < grid.x h := grid.start.symm.trans_lt (grid_mono hh)
  have hn : 0 ≤ S*D (grid.x k) (grid.x h) := mul_nonneg S_real.le (D_nn _ hp)
  rw [gap_eq] at hn ⊢
  have he := mul_le_mul_of_nonneg_left (exp_bounds h).1 N_real.le
  have hd (x : ℕ) : ((x/h:ℕ):ℝ)*(h:ℝ) ≤ x := by exact_mod_cast Nat.div_mul_le_self x h
  unfold gapAt
  split
  · next hb =>
      rcases le_total (N * expLo h) ((k+N-h)*expHi k) with hc | hc
      · rw [Nat.sub_eq_zero_of_le hc,Nat.zero_div,Nat.cast_zero]
        exact hn
      · have ht := hd (N * expLo h - (k+N-h)*expHi k)
        rw [Nat.cast_sub hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb.le,Nat.cast_add] at ht
        have hhh : (h:ℝ) < k+N := by exact_mod_cast hb
        rw [le_div_iff₀ hh']
        linarith only [ht,he,mul_le_mul_of_nonneg_left (exp_bounds k).2
          (sub_nonneg.mpr hhh.le)]
  · next hb =>
      have hb' := le_of_not_gt hb
      have ht := hd (N * expLo h + (h-(k+N))*expLo k)
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb',Nat.cast_add] at ht
      have hhh : (k:ℝ)+N ≤ h := by exact_mod_cast hb'
      rw [le_div_iff₀ hh']
      exact ht.trans (add_le_add he
        (mul_le_mul_of_nonneg_left (exp_bounds k).1 (sub_nonneg.mpr hhh)))

lemma gapD_bound {i j : ℕ} (hi : i < last) (hj : j < last)
    {r z : ℝ} (hr : r ∈ grid.cell i) (hz : z ∈ grid.cell j) (hz' : 0 < z) :
    (gapD i j:ℝ) ≤ S*D r z := by
  have hs := S_real.le
  unfold gapD
  split
  · next h =>
      have hh := grid_mono.monotone (show j+1 ≤ i from h)
      exact (gapAt_bound i (j+1) (Nat.succ_pos j)).trans
        (mul_le_mul_of_nonneg_left (right_gap hz' (hz.2 hj) hh hr.1) hs)
  split
  · next h =>
      have hh := grid_mono.monotone (show i+1 ≤ j from h)
      have h₀ : 0 < j := lt_of_le_of_lt (Nat.zero_le i) h
      have hp : 0 < grid.x j := grid.start.symm.trans_lt (grid_mono h₀)
      exact (gapAt_bound (i+1) j h₀).trans (mul_le_mul_of_nonneg_left
        (left_gap ((grid_nn i).trans hr.1) hz' (hr.2 hi) hh hp hz.1) hs)
  · rw [Nat.cast_zero]
    exact mul_nonneg hs (D_nn _ hz')

lemma cast_sub_floor (x y : ℕ) : (x:ℝ) - y ≤ ((x-y:ℕ):ℝ) := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]
  · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (Nat.cast_nonneg _)

theorem cell_bound : CellBound grid grid cells := by
  intro i hi j hj r hr z hz hz'
  change i ≤ last at hi
  change j ≤ last at hj
  rw [cell_eq, cells,le_div_iff₀ S_real, entry]
  have hd := mul_nonneg S_real.le (D_nn r hz')
  split
  · next hi' =>
      split
      · next hj' =>
          have he := cast_sub_floor (rowR j + offset) (100*gapD i j)
          rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
          linarith only [he,rowR_bound hj' hz hz',gapD_bound hi' hj' hr hz hz']
      · next hj' =>
          rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
          have hm : j = last := le_antisymm hj (le_of_not_gt hj')
          subst j
          linarith only [hd,tail_bound hz]
  · rw [Nat.cast_add]
    linarith only [hd,mul_le_mul_of_nonneg_left (R_one hz'.le) S_real.le]

end Sharp.FO.Small
