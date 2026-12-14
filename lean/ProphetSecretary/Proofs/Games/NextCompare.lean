module

public import ProphetSecretary.Proofs.Games.NextReward
public import ProphetSecretary.Proofs.Games.NextTerms
public import ProphetSecretary.Proofs.Games.NextLabelTerm
public import ProphetSecretary.Proofs.Games.NextStream

/-! Compare expected scores by conditioning on the first observation.
The no-arrival term, each possible first label, and the first stream point
are disjoint cases up to null sets. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game
variable {G : Game} {B : ℝ} {f g : Test}

theorem split_mean (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (hf : Obs G f) :
    mean G f = (∫⁻ w, if offers G w = ∅ then f ∅ else 0 ∂law G) +
      earliestPart G f 0 + ∑ i ∈ ha.toFinset, earliestPart G f (i+1) := by
  have he : Measurable (fun w => if offers G w = ∅ then f ∅ else 0) :=
    Measurable.ite (measurable_empty G) measurable_const measurable_const
  have hw : Measurable (fun w => (if offers G w = ∅ then f ∅ else 0) + streamTerm G f w) :=
    he.add (stream_meas hf)
  rw [mean,lintegral_congr_ae (terms_ae h ha hν f),
    lintegral_add_left hw,lintegral_add_left he,stream_eq h hν hf,
    lintegral_finsetSum _ (fun i _ => label_meas hf i)]
  congr 1
  apply Finset.sum_congr rfl
  exact fun i hi => label_eq h hν hf (by simpa using hi)

theorem compare (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (hf : Obs G f) (hg : Obs G g) (h0 : f ∅ ≤ g ∅) (hu : NextLe G f g) :
    mean G f ≤ mean G g := by
  rw [split_mean h ha hν hf,split_mean h ha hν hg]
  refine add_le_add (add_le_add (lintegral_mono fun w => ?_)
    (earliest_le h ha hν hf hg hu (mem_insert _ _))) (Finset.sum_le_sum fun i hi =>
      earliest_le h ha hν hf hg hu (Or.inr ⟨i,by simpa using hi,rfl⟩))
  split <;> first | exact h0 | exact le_rfl

end Sharp.PS.Next
