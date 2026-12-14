module

public import ProphetSecretary.Proofs.IID.BellmanData
public import ProphetSecretary.Proofs.IID.BellmanODE
public import ProphetSecretary.Proofs.Games.FlowDeriv
public import ProphetSecretary.Proofs.Games.CountPath

/-! Continuation values as functions of the elapsed fraction, before
and after the deterministic offer. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game

def vt (v : ℝ → ℝ) (s t : ℝ) := v (s*(1-t))
def ut (I : Ranked) (w : ℝ → ℝ) (s t : ℝ) :=
  if s*(1-t) = 0 then I.d else w (s*(1-t))/(s*(1-t))
def cost (I : Ranked) (s : ℝ) (C : ℝ → ℝ) (t : ℝ) :=
  ∫ z in (0:ℝ)..t, (∫ y, pos (y-C z) ∂I.μ s)
def K (I : Ranked) (w : ℝ → ℝ) (s : ℝ) := I.cost s (I.ut w s)

def budget (I : Ranked) (v w : ℝ → ℝ) (s a t : ℝ) :=
  if a < t then I.ut w s a + I.K w s a else max I.d (vt v s t) + I.K w s t

def target (_I : Ranked) (v w : ℝ → ℝ) (s : ℝ) (q : Bool) :=
  if q then w s/s else v s

def priceAt (I : Ranked) (v w : ℝ → ℝ) (s : ℝ) (q : Bool) (t z : ℝ) :=
  if q = true ∧ z < t then I.ut w s z else vt v s z

def rule (I : Ranked) (v w : ℝ → ℝ) (s : ℝ) (q : Bool) : Policy := fun _ E e =>
  let x := s * remaining e
  if source e = 0 then
    (if q = true ∧ ¬∃ b ∈ E, source b = 1 then
      (if x = 0 then I.U 0 else w x/x) else v x) ≤ amount e
  else v x ≤ I.d

theorem rem_mem {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    s*(1-t) ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hs.1.le (sub_nonneg.mpr ht.2),
    (mul_le_of_le_one_right hs.1.le (sub_le_self 1 ht.1)).trans hs.2⟩

end Sharp.IID.Ranked
