module

public import ProphetSecretary.Proofs.IID.MiddleOutputBox
public import ProphetSecretary.Proofs.IID.MiddleAugmentData

/-! Read a coordinate of the twice-augmented field, using the derivative
of the inner tangent block for the second derivative. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Output
open Expr

variable {n : ℕ}

def coord {α : Type} (z : Fin ((n+n)+(n+n)) → α) (i : Fin n) : Jet α :=
  ⟨primal (primal z) i,tangent (primal z) i,tangent (tangent z) i⟩

theorem coord_twice {z : ℝ → Fin ((n+n)+(n+n)) → ℝ} {s : ℝ}
    (h₁ : HasDerivAt (fun l => primal (primal (z l))) (tangent (primal (z s))) s)
    (h₂ : HasDerivAt (fun l => primal (z l)) (tangent (z s)) s) (i : Fin n) :
    Twice (fun l => coord (z l) i) s :=
  ⟨hasDerivAt_pi.mp h₁ i,hasDerivAt_pi.mp h₂ (Fin.natAdd n i)⟩

theorem coord_covers {Z : Fin ((n+n)+(n+n)) → Q} {z : Fin ((n+n)+(n+n)) → ℝ}
    (hz : ∀ i, (Z i).Holds (z i)) (i : Fin n) :
    Covers (coord Z i) (coord z i) :=
  ⟨hz ((i.castAdd n).castAdd (n+n)),hz ((Fin.natAdd n i).castAdd (n+n)),
    hz (Fin.natAdd (n+n) (Fin.natAdd n i))⟩

end Sharp.IID.Middle.Output
