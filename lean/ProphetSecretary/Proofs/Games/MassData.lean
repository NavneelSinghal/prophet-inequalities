module

public import ProphetSecretary.Trials

/-! Contact trials after the distinguished arrival and their limiting
quantities in cap.tex 270–377 and ran.tex 752–785. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.PS.Mass

def after (E : Normal) (j : ℕ) :=
  ∫ w, ∫ t in (0:ℝ)..1, ind (E.G.H j t w ∧ E.G.W j t w < E.a ∧ (w.1 0).1 < t)
    ∂volume ∂E.G.sample

def Γ (V q : ℝ) := 1 + V * Real.log (1/q)

def I (a V q : ℝ) := ∫ s in (0:ℝ)..1, (1-s) * pos (a - Γ V q * s)

def cutoff (a V q : ℝ) := min 1 (pos (a-V*(1-q)))

def B (a V q : ℝ) := cutoff a V q - (cutoff a V q)^2/2

structure Limits (E : Normal) (J : ℕ → ℕ) (q α R : ℝ) : Prop where
  index (n : ℕ) : J n ∈ E.ordinary.indices
  q_mem : q ∈ Icc E.q 1
  α_mem : α ∈ Icc (0:ℝ) 1
  r_mem : R ∈ Icc 0 (c*E.p*q)
  q_lim : Tendsto (fun n => E.qExcept (J n)) atTop (𝓝 q)
  α_lim : Tendsto (fun n => E.G.α (J n)) atTop (𝓝 α)
  after_lim : Tendsto (fun n => after E (J n)) atTop (𝓝 R)
  r_lim : Tendsto (fun n => E.G.R (J n) E.a) atTop (𝓝 (c*E.p*q))
  a_lim : Tendsto (fun n => E.G.A (J n) E.a) atTop (𝓝 ((E.a-E.d)*c*E.p*q))

structure Estimates (E : Normal) (V q α R : ℝ) : Prop where
  q_mem : q ∈ Icc E.q 1
  α_mem : α ∈ Icc (0:ℝ) 1
  r_mem : R ∈ Icc 0 (c*E.p*q)
  expiry : 1-c + (q-E.q)*R ≤ α
  before : c*E.p*q - 2*E.p^2*(E.a-E.d)^2 ≤ R
  eligibility : α * B E.a V q ≤ R
  gain : α * I E.a V q ≤ (E.a-E.d)*c*E.p*q

end Sharp.PS.Mass
