module

public import ProphetSecretary.Proofs.Windows.GridCells
public import ProphetSecretary.Proofs.Windows.StripStarBase

/-! Endpoint sums for the two time bounds and the denominator in the
discount calculation. The profile need not be affine on the grid. -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Sharp.Windows.Strip.DiscountGrid
open StripDP Single

variable {a : Test} {i j : ℕ} {G f : Fn}

private theorem rectangles (v : Grid.Valid a) (hi : i ≤ a.m)
    (hf : AntitoneOn f (Icc 0 (a.t i))) :
    (∑ k ∈ Finset.range i, f (a.t (k+1))) / a.m ≤ (∫ x in (0:ℝ)..a.t i, f x) ∧
    (∫ x in (0:ℝ)..a.t i, f x) ≤ (∑ k ∈ Finset.range i, f (a.t k)) / a.m := by
  have h (k : ℕ) (hk : k < i) : AntitoneOn f (Icc (a.t k) (a.t (k+1))) :=
    hf.mono (Icc_subset_Icc (v.t_unit (hk.le.trans hi)).1 (v.t_mono.monotone hk))
  have int (k : ℕ) (hk : k < i) : IntervalIntegrable f volume (a.t k) (a.t (k+1)) := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le (v.t_mono.monotone (Nat.le_succ k))]
    exact h k hk
  have hs := intervalIntegral.sum_integral_adjacent_intervals int
  rw [Grid.t_zero] at hs
  rw [← hs, Finset.sum_div, Finset.sum_div]
  constructor <;> refine Finset.sum_le_sum fun k hk => ?_ <;>
    replace hk := Finset.mem_range.mp hk <;>
    have hxy := v.t_mono.monotone (Nat.le_succ k)
  · have hh := intervalIntegral.integral_mono_on hxy intervalIntegrable_const (int k hk)
      (fun x hx => h k hk hx (right_mem_Icc.mpr hxy) hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul, v.width, one_div, inv_mul_eq_div] at hh
  · have hh := intervalIntegral.integral_mono_on hxy (int k hk) intervalIntegrable_const
      (fun x hx => h k hk (left_mem_Icc.mpr hxy) hx hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul, v.width, one_div, inv_mul_eq_div] at hh

private theorem reciprocal {Y : ℝ} (hp : Positive G 1 Y) :
    AntitoneOn (fun x => 1 / ζ G 1 Y x) (Icc 0 Y) :=
  fun _ hx _ hy hxy => one_div_le_one_div_of_le (hp.zpos _ hx)
    (zeta_mono hp.cont (fun x h => (hp.pos x h).le) hp.hb hp.hy hx hy hxy)

/-- Positivity of ζ at zero for U integrated up to node j suffices for
all three estimates since L ≤ U and i ≤ j. -/
theorem bounds (ha : a.valid) (hij : i ≤ j) (hj : j ≤ a.m)
    (hz : 0 < ζ a.p.U 1 (a.t j) 0) :
    Star.theta a.p.U (a.t i) ≤ (∑ k ∈ Finset.range i, 1/ζ a.p.U 1 (a.t i) (a.t k))/a.m ∧
    (∑ k ∈ Finset.range j, 1/ζ a.p.L 1 (a.t j) (a.t (k+1)))/a.m ≤ Star.theta a.p.L (a.t j) ∧
    mass a.p.U 1 (a.t j) ≤ (∑ k ∈ Finset.range j, 1/(ζ a.p.U 1 (a.t j) (a.t k))^2)/a.m := by
  have v : Grid.Valid a := ⟨ha⟩
  have hlu : ∀ x ∈ unit, a.p.L x ≤ a.p.U x := fun x hx => (ha.2.2.2.2.2.2.2.2.2.1 x hx).2
  have hu : ∀ x ∈ unit, 0 < a.p.U x := fun x hx => (v.L hx).trans_le (hlu x hx)
  have hm := zeta_mono v.hp.2.1.1 (fun x hx => (hu x hx).le) zero_le_one (v.t_unit hj)
  have hp : Positive a.p.U 1 (a.t j) :=
    ⟨v.hp.2.1.1, zero_le_one, v.t_unit hj, hu, fun x hx =>
      hz.trans_le (hm (left_mem_Icc.mpr (v.t_unit hj).1) hx hx.1)⟩
  have h₀ := Star.positive_of_le hp.cont hp.pos hp (fun _ _ => le_rfl)
    (show a.t i ∈ Icc 0 (a.t j) from ⟨(v.t_unit (hij.trans hj)).1, v.t_mono.monotone hij⟩)
  have h₁ := Star.positive_of_le v.hp.1.1 (fun _ hx => v.L hx) hp hlu (right_mem_Icc.mpr hp.hy.1)
  have hd : AntitoneOn (dens a.p.U 1 (a.t j)) (Icc 0 (a.t j)) :=
    fun _ hx _ hy hxy => one_div_le_one_div_of_le (sq_pos_of_pos (hp.zpos _ hx))
      (pow_le_pow_left₀ (hp.zpos _ hx).le (hm hx hy hxy) 2)
  exact ⟨(rectangles v (hij.trans hj) (reciprocal h₀)).2,
    (rectangles v hj (reciprocal h₁)).1, (rectangles v hj hd).2⟩

end Sharp.Windows.Strip.DiscountGrid
