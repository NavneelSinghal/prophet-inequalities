module

public import ProphetSecretary.Proofs.FO.SmallEnvelopeNodes
public import ProphetSecretary.Proofs.FO.SmallMass

/-! Recover a certified column bound from a strict scaled prefix comparison
(free-order.tex:2003 and 2024). -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.FO.Small

theorem column_of_sum (_hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    {r j b : ℕ} (hr : 0 < r) (hu : r ≤ last)
    (h : ((j:ℝ)+1)*eps (b+1)*S < ((j:ℝ)+1)*S^2 *
      ∑ i ∈ Finset.range r, (prefixMax cells i last - prefixMax cells i j)*mass grid i)
    {v : ℕ} (hv : tHi r ≤ v) :
    ColumnBound grid grid cells j (edge N (b+1)) ((v:ℝ)/S) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  refine .inr ⟨k,hu,(tHi_ge hu).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) Mass.S_pos.le),?_⟩
  have he (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      mass grid i = kernelP root (t₀ (grid.x (i+1))) - kernelP root (t₀ (grid.x i)) := by
    have hh : i+1 ≤ grid.m := (Finset.mem_range.mp hi).trans_le hu
    rw [mass,Loss.stop,Loss.stop,ite_eq_left hh,ite_eq_left ((Nat.le_succ i).trans hh)]
  have hs := Mass.S_pos
  rw [Env.eps_scaled]
  apply (mul_lt_mul_iff_right₀ (show 0 < ((j:ℝ)+1)*(S:ℝ)^2 by positivity)).mp
  rw [show ((j:ℝ)+1)*(S:ℝ)^2*((eps (b+1):ℝ)/S) = ((j:ℝ)+1)*eps (b+1)*S by
    field_simp]
  refine h.trans_eq (congrArg (fun x => ((j:ℝ)+1)*S^2*x) ?_)
  exact Finset.sum_congr rfl fun i hi => by rw [he i hi]; rfl

end Sharp.FO.Small
