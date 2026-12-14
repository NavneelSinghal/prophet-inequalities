module

public import ProphetSecretary.Proofs.FO.SmallEnvelopeTrap
public import ProphetSecretary.Proofs.FO.SmallEnvelopeTests

/-! The finite envelope assertion in free-order.tex:1990–2042.
The only input still required here is the validity of the column bounds,
which follows separately from the row and prefix-loss calculations. -/
@[expose] public section
noncomputable section
namespace Sharp.FO.Small.Env

theorem finite (columns : ∀ b ∈ uppers, ∀ j ≤ last, 0 < j →
    ColumnBound grid grid cells j (edge N (b+1)) ((v b j:ℝ)/S)) :
    ∀ k < N, ∃ w : ℕ → ℝ,
      (∀ i ≤ N, Node grid grid cells (edge N (k+1)) (node N i) (w i)) ∧
      ∀ y ∈ ({0,0.1} : Set ℝ), 0.21548271207093034812 - edge N k +
        score (trap N (node N) w (0.74544034*1.45*y)) y ≤ -0.00056 := by
  intro k hk
  obtain ⟨hb,_,hl,hu⟩ := upper_spec k hk
  obtain ⟨best,m,hcheck⟩ := checked (upper k) hb
  obtain ⟨h,hnum⟩ := verified hcheck
  refine ⟨w (packed (upper k)) best,h.nodes _ ?_,?_⟩
  · intro j hj hj'
    exact shifted_column (columns _ hb j hj hj') hu le_rfl
  · intro y hy
    exact (add_le_add_left (sub_le_sub_left hl _) _).trans (endpoints hnum y hy)

end Sharp.FO.Small.Env
