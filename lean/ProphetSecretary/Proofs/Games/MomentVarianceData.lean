module

public import ProphetSecretary.Proofs.Games.TrialRestoreODE
public import ProphetSecretary.Proofs.Games.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game
variable {G : Game} {E : Normal} {B h u v : ℝ} {μ : Law}

/-! cap.tex:462–558. Trial contributions to the second moment
of the shortfall below h. The label variance uses two independent
draws, retaining only the positive part of their difference. -/

def drop (h v x : ℝ) := pos (min x h - v)
def labelJump (μ : Law) (h v : ℝ) :=
  ∫ x, ∫ y, pos (drop h v x - drop h v y)^2 ∂μ ∂μ
def streamJump (μ : Law) (h v : ℝ) :=
  ∫ x, drop h v x ^ 2 ∂μ
def jumps (G : Game) (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => streamJump G.ν h
  | i+1 => labelJump (G.law i) h

def saved (h x : ℝ) := h^2 - pos (h-x)^2
def taken (μ : Law) (h v : ℝ) := ∫ x, if v < x then saved h x else 0 ∂μ
def ramp (μ : Law) (h : ℝ) (n : ℕ) (v : ℝ) :=
  ∫ x, min 1 ((n:ℝ) * pos (x-v)) * saved h x ∂μ

def charge (G : Game) (h : ℝ) (n j : ℕ) (v : ℝ) :=
  jumps G h j v + ramp (G.marks j) h n v

def part (G : Game) (j : ℕ) (f : ℝ → ℝ) := Trial.pay G G G j f

def target (G : Game) (h : ℝ) (j : ℕ) :=
  part G j (jumps G h j) + part G j (taken (G.marks j) h)

def FiniteIneq : Prop := ∀ {G : Game} {B h : ℝ}, Flow.regular G B → G.J = 1 →
    ∀ A : Finset ℕ, (A : Set ℕ) = G.active → 0 ≤ h → ∀ n : ℕ,
    2 * G.A 0 h + (part G 0 (charge G h n 0) +
      ∑ i ∈ A, part G (i+1) (charge G h n (i+1))) ≤ h^2

end Sharp.PS.Moment
