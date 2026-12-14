module

public import ProphetSecretary.Proofs.Fixed.CentralAssembly
public import ProphetSecretary.Proofs.Fixed.CentralODE
public import ProphetSecretary.Proofs.Fixed.CentralReach

/-! The finite central comparison, fix.tex:1250–1270. The comparison for
each mark is supplied separately. The raised stream is the image of the
ordinary log measure under the stated raising map. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {ν : Law} {z : ℝ} {i : ℕ}

theorem finite (hfirst : Gain.FirstOffer) (hl : 0.72 ≤ C) (hcomp : Comparison)
    (h : F.base) (hr : centralRange F.l F.a) (hz : reference F.l F.a z)
    (hs : scale F.l F.a z F.G) (hν : raised F.l F.a z F.G ν F.plan)
    (hm : ν = liftLaw F z) (hb : F.d < F.E.B F.labels 1)
    (hc : F.bounded (cap F.l F.a z))
    (hv : C * (restricted F.d ν 1).P ≤ (restricted F.d ν 1).V) :
    C * F.E.G.P + 0.000001 * (∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i) ≤ F.E.G.V := by
  have hp := refLaw h hz.1 hν
  obtain ⟨hu,hw⟩ := affine_le h hp
  exact assemble hfirst hl hcomp h hr hz hs hν hm hb hc hv (fun _ hx => reach h hp hu hw hx)

end Sharp.Fixed.Central
