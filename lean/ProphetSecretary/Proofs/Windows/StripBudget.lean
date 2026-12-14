module

public import ProphetSecretary.Proofs.Windows.StripQuadrature
public import ProphetSecretary.Proofs.Windows.StripPrefix
public import ProphetSecretary.Proofs.Windows.StripBaseCost
public import ProphetSecretary.Proofs.Windows.StripAssemble
import Mathlib.Tactic.Linarith

/-! A finite endpoint test for the distinguished prefix and the final budget. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.Strip
open StripDP

def PrefixTest (a : Test) (b : ℝ) : Prop :=
  (a.star = 0 ∧ 0 ≤ b) ∨ ∃ i j : ℕ, i ≤ j ∧ j ≤ a.m ∧
    0 < ζ a.p.L 1 (a.t i) 0 ∧
    (∑ k ∈ Finset.range i, (1/ζ a.p.L 1 (a.t i) (a.t k) +
      1/ζ a.p.L 1 (a.t i) (a.t (k+1)))/2)/a.m ≤ a.star ∧
    (0 < ζ a.p.L 1 (a.t j) 0 → a.star ≤
      (∑ k ∈ Finset.range j, 1/ζ a.p.L 1 (a.t j) (Prefix.mid a k))/a.m) ∧
    a.star * a.p.H (a.t j) - (∑ k ∈ Finset.range i,
      (a.p.H (a.t j)-a.p.H (Prefix.mid a k))/ζ a.p.L 1 (a.t i) (Prefix.mid a k))/a.m ≤ b

variable {a : Test} {W χ : ℕ → ℝ} {b d : ℝ}

theorem PrefixTest.sound (h : PrefixTest a b) (ha : a.valid) (hm : Kernel.Mesh a) :
    ∃ u : Cut, u.solves (fun _ => 1) a.p.L a.star ∧
      (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) ≤ b := by
  rcases h with ⟨h0,hb⟩ | ⟨i,j,hij,hj,hz,hl,hr,hb⟩
  · obtain ⟨u,hu,he⟩ := Prefix.zero ha h0
    exact ⟨u,hu,he.trans_le hb⟩
  have v : Grid.Valid a := ⟨ha⟩
  have hi := hij.trans hj
  obtain ⟨u,hu,hp⟩ := Prefix.bound_of_left ha
    ⟨(v.t_unit hi).1,v.t_mono.monotone hij⟩ (v.t_unit hj) hz
    ((Prefix.theta_bounds ha hi hz).2.trans hl)
    (fun h => (hr h).trans (Prefix.theta_bounds ha hj h).1)
  exact ⟨u,hu,hp.trans ((sub_le_sub_left (Prefix.loss_bound ha hm hi hz hij hj) _).trans hb)⟩

structure Budget (a : Test) (W χ : ℕ → ℝ) (d : ℝ) where
  R : ℕ → ℝ
  base : ℝ
  startCost : ℝ
  charge : ℝ
  log : ∀ i ≤ 4000, a.t i * Real.log (a.t i) ≤ R i
  quadrature : (∑ i ∈ Finset.range 4000, BaseCost.value a W χ (BaseCost.endpoint a R) i)/8000 ≤ base
  constant : PrefixTest a startCost
  cost : (∫ r in (0:ℝ)..1, -Real.log r*a.p.ℓ r) ≤ charge
  total : base + startCost + charge + d ≤
    if a.g = 0.72 then 0.999598300 else 0.999999115

theorem Budget.sound (h : Budget a W χ d) (ha : a.valid) (hn : a.m = 4000)
    (hm : BaseCost.Mesh a W χ) (hk : Kernel.Mesh a) :
    ∃ u : Cut, u.solves (fun _ => 1) a.p.L a.star ∧ Expenses a u d := by
  obtain ⟨u,hu,hp⟩ := h.constant.sound ha hk
  have hb := (BaseCost.bound4000 ha hn hm h.log).trans h.quadrature
  exact ⟨u,hu,(add_le_add (add_le_add (add_le_add hb hp) h.cost) le_rfl).trans h.total⟩

end Sharp.Windows.Strip
