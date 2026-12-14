module

public import ProphetSecretary.Proofs.Games.MomentVariancePassage
public import ProphetSecretary.Proofs.Games.MomentRampLimit
public import ProphetSecretary.Proofs.Games.MomentChargeLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

theorem variance_limit (b : FiniteIneq) {E : Normal} (hE : E.valid) {h : ℝ} (hh : 0 ≤ h)
    (A : Finset ℕ) (hA : ↑A ⊆ E.G.active) :
    2*E.G.A 0 h + (target E.G h 0 + ∑ i ∈ A, target E.G h (i+1)) ≤ h^2 := by
  have hb := hE.2.2.2.1
  have hp := First.stream_pos (show E.G.finiteUnit from ⟨hE.1.1,hE.2.1,hE.2.2.1⟩)
  have hg : Flow.regular E.G E.G.V :=
    ⟨hb,hE.1.1.2.1,hE.1.2.1,hp.1,hp.2.and (hb.2.2.2.1.mono fun _ hy => hy.2)⟩
  exact variance_passage b hg hE.2.1 hh A hA
    (fun n _ hj => part_charge_cut hg hh n hj) (fun _ hj => part_charge_limit hg hh hj)

end Sharp.PS.Moment
