module

public import ProphetSecretary.Proofs.Fixed.DirectCutoff
public import ProphetSecretary.Proofs.Fixed.DirectRate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss
variable {l L a A r b k x y q G s : ℝ} {f g : Fn} {c : Cells}


/-! Parameter and corner checks for the direct comparison. The five
curvature bounds are consequences of the parameter range. -/

structure Band where
  l : ℝ
  L : ℝ
  a : ℝ
  A : ℝ
  low : 0 < l
  high : L ≤ 0.65
  left : 0 < a
  right : A < 1

namespace Band
variable (d : Band)

theorem rate_mem (hr : r ∈ Icc d.l d.L) : r ∈ Ioc (0:ℝ) 0.65 :=
  ⟨d.low.trans_le hr.1,hr.2.trans d.high⟩

theorem alpha_mem : Icc d.a d.A ⊆ Ioo (0:ℝ) 1 :=
  fun _ hb => ⟨d.left.trans_le hb.1,hb.2.trans_lt d.right⟩

def Corners (c : Cells) (q : ℝ) :=
  (∀ t ∈ ({d.l,d.L} : Set ℝ), ∀ u ∈ ({d.a,d.A} : Set ℝ), Corner t u c q) ∧
  0.000001 < q - penalty d.l d.L d.a d.A

private theorem ends {t u : ℝ} (h : t ≤ u) : ({t,u} : Set ℝ) ⊆ Icc t u := by
  intro v hv
  rcases hv with rfl|hv
  · exact left_mem_Icc.mpr h
  have hh : v = u := hv
  exact hh.symm ▸ right_mem_Icc.mpr h

theorem box (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A) (hc : d.Corners c q) :
    Box d.l d.L d.a d.A c q := by
  have h₁ := ends (hr.1.trans hr.2)
  have h₂ := ends (hb.1.trans hb.2)
  refine ⟨fun _ ht => rate c d.low d.high (d.alpha_mem ht),
    fun _ ht => cutoff c (d.rate_mem (h₁ ht)) d.alpha_mem,?_,hc.1,hc.2⟩
  intro t ht u hu
  have hl := d.rate_mem (h₁ ht)
  have ha := d.alpha_mem (h₂ hu)
  exact ⟨hl.1,ha.1,curve_time hl ha,fun _ => mark hl.1 hl.2 ha.1,curve_rank hl ha⟩

theorem certify (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hc : d.Corners c q) (ht : ∀ k ∈ Ioc 0 r, Row r b G k c) :
    ∃ D : Fn, Windows.steps D ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) ∧
      (∀ k ∈ Ioc 0 r, ∃ t, debit r b G k D t) ∧ 0.000001 < direct r b D :=
  DirectCheck.certify hr hb (d.box hr hb hc) ht

end Band
end Sharp.Fixed.DirectCheck
