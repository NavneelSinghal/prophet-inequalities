module

public import ProphetSecretary.Proofs.Fixed.DirectCheckCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
variable {l a x ρ q : ℝ} {c : Cells} {m n : ℕ}

def timeValue (l a ρ x : ℝ) (m : ℕ) :=
  mean m (fun i => integrand l a ρ x (mid m i)) + cplus * success ρ * x

def deduction (m : ℕ) (c : Cells) := 6/(24*(m:ℝ)^2) + 7*c.width^2/8

theorem mark_bound (h : Curve l a) (hm : 0 < m) (hρ : ρ ∈ Icc 0 l)
    (hb : ∀ i ≤ c.n, q ≤ timeValue l a ρ (c.edge i) m - c.D (c.edge i)) :
    q - deduction m c ≤ lower l a c.D ρ := by
  have he (j : ℕ) (hj : j ≤ c.n) :
      q - 6/(24*(m:ℝ)^2) + c.D (c.edge j) ≤ value l a ρ (c.edge j) := by
    have hc := midpoint_rule hm (time_int h ρ (c.edge j))
      (h.time ρ hρ _ (c.edge_mem hj))
    change _ ≤ correction l a ρ (c.edge j) at hc
    have hh := hb j hj
    unfold timeValue at hh
    unfold value
    linarith only [hc,hh]
  have : Nonempty unit := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  refine le_ciInf fun y => ?_
  obtain ⟨i,hi,hx,hd⟩ := c.attained y.2
  have hu (j : ℕ) (hj : j ≤ c.n) (hj' : c.edge j ∈ c.band i) :
      q - 6/(24*(m:ℝ)^2) + c.loss i ≤ value l a ρ (c.edge j) :=
    (add_le_add le_rfl (c.le_D hi hj')).trans (he j hj)
  have hc := secant (h.mark ρ hρ) (c.edge_mem hi.le) (c.edge_mem hi) hx (by norm_num)
    (hu i hi.le ⟨le_rfl,c.ordered i hi⟩) (hu (i+1) hi ⟨c.ordered i hi,le_rfl⟩)
  have hw := pow_le_pow_left₀ (sub_nonneg.mpr (c.ordered i hi)) (c.mesh i hi) 2
  change _ ≤ value l a ρ y - c.D y
  rw [hd,deduction]
  linarith only [hc,hw]

/-- At each rank, certify a lower bound at every mark grid endpoint.
The time samples and the rank nodes use the exact grids. Any downward
rounded value accepted by the verifier also suffices here. -/
def Corner (l a : ℝ) (c : Cells) (q : ℝ) : Prop :=
  ∃ (m n : ℕ) (score : ℕ → ℝ), 0 < m ∧ 0 < n ∧
  (∀ j ≤ n, ∀ i ≤ c.n, score j ≤ timeValue l a (node l n j) (c.edge i) m - c.D (c.edge i)) ∧
  q ≤ (1-cplus)*u l a + (affine l a).U 1 - cplus +
    l*(trap n score - deduction m c - l^2/(144*(n:ℝ)^2))

theorem corner (h : Curve l a) (hb : Corner l a c q) : q ≤ direct l a c.D := by
  obtain ⟨m,n,score,hm,hn,hs,hq⟩ := hb
  exact hq.trans (add_le_add le_rfl (trapezoid_rule h.rate.le hn (rank_int c h)
    (rank_upper c h) score (deduction m c) fun j hj =>
      mark_bound h hm (node_mem h.rate.le hn hj) (hs j hj)))

end Sharp.Fixed.DirectCheck
