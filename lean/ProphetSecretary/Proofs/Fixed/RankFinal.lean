module

public import ProphetSecretary.Proofs.Fixed.RankComparison
public import ProphetSecretary.Proofs.Fixed.RankValue

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss

theorem by_rank (hfirst : Gain.FirstOffer) (F : Reduction) (h : F.base) (hp : F.linearPlan)
    (hb : F.d < F.E.B F.labels 1) (hc : F.bounded (cap F.l F.a 0)) (D : Fn)
    (hD : Windows.steps D)
    (ht : ∀ i ∈ F.labels, ∃ t, debit F.l F.a F.G (F.E.kᵢ i) D t) :
    direct F.l F.a D ≤ (F.E.G.V - 0.72263539*F.E.G.P)/F.G :=
  comparison hfirst h hp hb hc hD ht (value h (Or.inl hp))

end Sharp.Fixed.Rank
