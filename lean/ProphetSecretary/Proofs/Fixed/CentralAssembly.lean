module

public import ProphetSecretary.Proofs.Fixed.CentralSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {ν : Law} {z : ℝ} {i : ℕ}
open Loss

theorem credit_upper (hl : 0.72 ≤ C) (h : F.base) (hz : reference F.l F.a z)
    (hν : F.referenceLaw ν) (hm : ν = liftLaw F z)
    (hR : ∀ x ≥ 0, F.R (F.d + F.G*x) ≤ meanLength F.l F.a x -
      (1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))) * second F.l F.a x) :
    (∑' i : F.labels, F.E.kᵢ i * ∫ y, credit F.l F.a z y ∂F.logDraw i) ≤
      F.adjustment ν / F.G := by
  obtain ⟨hi,he⟩ := adjustment h hz.1 hν hm
  obtain ⟨hj,hj'⟩ := credit_integral h hz.1 (C₁_anti h).intervalIntegrable
  rw [← hj',he]
  refine intervalIntegral.integral_mono_on hz.1.le hj hi
    (fun x hx => credit_le h hl hz hx.2 (hR x hx.1))

theorem assemble (hfirst : Gain.FirstOffer) (hl : 0.72 ≤ C) (hcomp : Comparison)
    (h : F.base) (hr : centralRange F.l F.a) (hz : reference F.l F.a z)
    (hs : scale F.l F.a z F.G) (hν : raised F.l F.a z F.G ν F.plan)
    (hm : ν = liftLaw F z) (hb : F.d < F.E.B F.labels 1)
    (hc : F.bounded (cap F.l F.a z))
    (hv : C * (restricted F.d ν 1).P ≤ (restricted F.d ν 1).V)
    (hR : ∀ x ≥ 0, F.R (F.d + F.G*x) ≤ meanLength F.l F.a x -
      (1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))) * second F.l F.a x) :
    C * F.E.G.P + 0.000001 * (∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i) ≤ F.E.G.V := by
  have hp := refLaw h hz.1 hν
  have hk := combined hfirst hcomp h hr hz hs hν hb hc
  have hu := hk.trans (add_le_add le_rfl (credit_upper hl h hz hp hm hR))
  have hg := (Copy.copy_value F h).1 ν hp
  have ht := Rank.value h (Or.inr ⟨ν,hp⟩)
  have hG := scale_pos h
  have hn : 0 ≤ ∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i := tsum_nonneg fun i =>
    mul_nonneg (success_mem h i.2).1.le (rate_pos h i.2).le
  have hh := le_mul_of_one_le_right hn h.2.2.2.2.2.2.2.2.1
  field_simp at hu
  dsimp only at hg
  linarith only [hg,hu,hv,ht,hh]

end Sharp.Fixed.Central
