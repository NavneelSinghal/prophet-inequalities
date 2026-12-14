module

public import ProphetSecretary.Proofs.FO.SmallMassBounds

/-! Directed enclosures for the finite row masses, the terminal row
and the threshold passed to the column test of small.py. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.FO.Small

theorem tLo_le {i : ℕ} (_hi : i ≤ last) : (tLo i : ℝ)/S ≤ t₀ (grid.x i) :=
  Mass.tLo_le_of (exp_bounds i).2

theorem tHi_ge {i : ℕ} (_hi : i ≤ last) : t₀ (grid.x i) ≤ (tHi i : ℝ)/S :=
  Mass.tHi_ge_of (exp_bounds i).1

theorem massLo_scaled (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    {i : ℕ} (hi : i < last) : (massLo i : ℝ) ≤ S * mass grid i :=
  Mass.lower_mass hg hi (tLo_le hi) (tHi_ge hi.le)

theorem massHi_scaled (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    {i : ℕ} (hi : i ≤ last) : S * mass grid i ≤ (massHi i : ℝ) :=
  Mass.upper_mass hg hi (tLo_le hi) (fun hi' => tHi_ge hi')

theorem massLo_le (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    {i : ℕ} (hi : i < last) : (massLo i : ℝ)/S ≤ mass grid i := by
  rw [div_le_iff₀ Mass.S_pos,mul_comm]
  exact massLo_scaled hg hi

theorem massHi_ge (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    {i : ℕ} (hi : i ≤ last) : mass grid i ≤ (massHi i : ℝ)/S := by
  rw [le_div_iff₀ Mass.S_pos,mul_comm]
  exact massHi_scaled hg hi

end Sharp.FO.Small
