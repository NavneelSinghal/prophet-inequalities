module

public import ProphetSecretary.Proofs.Windows.StripNatTime
public import ProphetSecretary.Proofs.Windows.StripZero
import Mathlib.Tactic.NormNum

/-! Connect the control blocks to the integral of the input's step function.
Two controls using the same time partition and increments can share one
numerical check, regardless of their probability grids. -/

@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl

theorem input_b (p : Strip.Input) (r : Strip.Row) {i : ℕ} (hi : i < 4000) :
    (p.full r).b i = Integer.weight (p.omega i) := by
  rw [p.b_eq r hi]
  norm_num [Integer.weight, StripChord.S]

def Band.segment (b : Band) : ℕ × ℕ := (b.s, b.h - b.B)

def layoutOK (w : ℕ → ℤ) (e : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (s,v)::tail =>
    (List.range' (e-s) s).all (fun i => decide (w i = (v : ℤ))) &&
    layoutOK w (e-s) tail

theorem layoutStep {w : ℕ → ℤ} {s v e : ℕ} {tail : List (ℕ × ℕ)}
    (h : layoutOK w e [(s,v)] = true) (ht : layoutOK w (e-s) tail = true) :
    layoutOK w e ((s,v)::tail) = true := by
  rw [layoutOK,ht]
  exact h

theorem weights_layout (w : ℕ → ℤ) (e : ℕ) (bs : List Band) :
    weightsOK w e bs = layoutOK w e (bs.map Band.segment) := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    rw [weightsOK, List.map_cons, Band.segment, layoutOK, ih]

variable {bound : ℤ} {bs : List Band} {p : Strip.Input}

theorem Run.inputWeights (hr : Run bound 4000 none bs) (r : Strip.Row)
    (hw : weightsOK p.omega 4000 bs = true) :
    Weights (p.full r) 4000 bs :=
  hr.weights hw (fun _ hi => input_b p r hi)

theorem Run.layoutWeights (hr : Run bound 4000 none bs) (r : Strip.Row)
    {layout : List (ℕ × ℕ)} (hl : bs.map Band.segment = layout)
    (hw : layoutOK p.omega 4000 layout = true) :
    Weights (p.full r) 4000 bs := by
  apply hr.inputWeights
  rw [weights_layout, hl, hw]

end Sharp.Windows.StripDP.NatControl
