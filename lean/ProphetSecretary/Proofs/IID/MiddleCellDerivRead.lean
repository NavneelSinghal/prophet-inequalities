module

public import ProphetSecretary.Proofs.IID.MiddleOutputCoord
import Mathlib.Tactic.FieldSimp

/-! Read the terminal derivatives from either one or two augmentations. -/

@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Cell
open Output Expr
variable {α : Type} {n : ℕ}

def coord1 (o : Ops α) (z : Fin (n+n) → α) (i : Fin n) : Jet α :=
  ⟨primal z i,tangent z i,o.zero⟩

def read1 (o : Ops α) (l : α) (z : Fin 14 → α) : Jet α :=
  Jet.terminal o l (coord1 (n := 7) o z 1) (coord1 (n := 7) o z 2)
    (coord1 (n := 7) o z 3)

def read2 (o : Ops α) (l : α) (z : Fin 28 → α) : Jet α :=
  Jet.terminal o l (coord (n := 7) z 1) (coord (n := 7) z 2) (coord (n := 7) z 3)

theorem read1_holds {l : ℝ} {L : Q} {Z : Fin 14 → Q} {z : Fin 14 → ℝ}
    (hl : L.Holds l) (hz : ∀ i, (Z i).Holds (z i)) (ho : ok L (Z 1) (Z 2) = true) :
    Covers (read1 boxOps L Z) (read1 realOps l z) := by
  have hc (i : Fin 7) : Covers (coord1 boxOps Z i) (coord1 realOps z i) :=
    ⟨hz (i.castAdd 7),hz (Fin.natAdd 7 i),Covers.zero⟩
  exact terminal_holds hl (hc 1) (hc 2) (hc 3) ho

theorem read2_holds {l : ℝ} {L : Q} {Z : Fin 28 → Q} {z : Fin 28 → ℝ}
    (hl : L.Holds l) (hz : ∀ i, (Z i).Holds (z i)) (ho : ok L (Z 1) (Z 2) = true) :
    Covers (read2 boxOps L Z) (read2 realOps l z) :=
  terminal_holds hl (coord_covers (n := 7) hz 1) (coord_covers (n := 7) hz 2)
    (coord_covers (n := 7) hz 3) ho

private theorem quotient {s : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hf : HasDerivAt f u s) (hg : HasDerivAt g v s) (hp : g s ≠ 0) :
    HasDerivAt (fun x => f x / g x) ((u - f s/g s*v)/g s) s := by
  convert hf.div hg hp using 1
  field_simp

theorem read1_deriv {z : ℝ → Fin 14 → ℝ} {s : ℝ}
    (hd : HasDerivAt (fun l => primal (n := 7) (z l)) (tangent (z s)) s)
    (hp : z s 2 ≠ 0) (hx : χ s (z s 1) (z s 2) ≠ 0) :
    HasDerivAt (fun l => surplus l (z l 1) (z l 2) (z l 3))
      (read1 realOps s (z s)).d s := by
  have ht := hasDerivAt_pi.mp hd 1
  have hk := hasDerivAt_pi.mp hd 2
  have hz := hasDerivAt_pi.mp hd 3
  have hi := hasDerivAt_const s (1:ℝ)
  have hc := hasDerivAt_const s lower
  have hl := hasDerivAt_id' s
  have hm := (hl.neg.mul (hi.sub ht)).exp
  have he := hl.neg.exp
  have hu := hm.add (quotient ((hc.mul hl).mul he) hk hp)
  exact (hl.mul ((hi.sub hc).sub (he.mul hz))).add ((hk.mul hm).mul (hu.log hx))

theorem read2_deriv {z : ℝ → Fin 28 → ℝ} {s : ℝ}
    (h₁ : HasDerivAt (fun l => primal (n := 7) (primal (z l))) (tangent (primal (z s))) s)
    (h₂ : HasDerivAt (fun l => primal (n := 14) (z l)) (tangent (z s)) s)
    (hp : z s 2 ≠ 0) (hx : χ s (z s 1) (z s 2) ≠ 0) :
    HasDerivAt (fun l => surplus l (z l 1) (z l 2) (z l 3)) (read2 realOps s (z s)).d s ∧
    HasDerivAt (fun l => (read2 realOps l (z l)).d) (read2 realOps s (z s)).dd s := by
  have hc (i : Fin 7) := coord_twice (n := 7) (z := z) h₁ h₂ i
  exact surplus_deriv (hc 1) (hc 2) (hc 3) hp hx

end Sharp.IID.Middle.Cell
