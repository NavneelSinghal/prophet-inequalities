module

public import ProphetSecretary.Proofs.FO.SmallRowProof
public import ProphetSecretary.Proofs.FO.SmallCheckTop
public import ProphetSecretary.Proofs.FO.SmallConcaveData

/-! All finite row maxima of free-order/supplement/small.py, aggregate.
The tail column is included. -/

@[expose] public section
namespace Sharp.FO.Small

theorem row_upper (i : ℕ) (hi : i < last) : ∀ j ≤ last, entry i j ≤ top i + offset := by
  have hc : Row.Checked := ⟨fastRowR_eq, fastExpLo_eq, fastExpHi_eq, F_conc, F_conv,
    F₂_conc, F₂_conv, rowR_anti⟩
  exact fun _ hj => Row.bound hc hi (top_eq hi) hj

end Sharp.FO.Small
