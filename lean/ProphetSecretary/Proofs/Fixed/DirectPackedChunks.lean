module

public import ProphetSecretary.Proofs.Fixed.DirectPackedData

/-! Independent midpoint chunks keep each kernel reduction small. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.PackedRank
open IID.Middle

theorem weights_append {n : ℕ} {ρ : ℕ → Q}
    {ts ts' : List ℤ} {ps qs ps' qs' : List ℕ}
    (h : weightsOK n ρ ts ps qs = true) (h' : weightsOK n ρ ts' ps' qs' = true) :
    weightsOK n ρ (ts ++ ts') (ps ++ ps') (qs ++ qs') = true := by
  induction ts generalizing ps qs with
  | nil =>
    cases ps <;> cases qs <;> try contradiction
    exact h'
  | cons t ts ih =>
    obtain _|⟨p,ps⟩ := ps <;> [contradiction; skip]
    obtain _|⟨q,qs⟩ := qs <;> [contradiction; skip]
    rw [weightsOK,Bool.and_eq_true] at h
    rw [List.cons_append,List.cons_append,List.cons_append,weightsOK,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

end Sharp.Fixed.Cert.Direct.PackedRank
