module

public import ProphetSecretary.Proofs.Games.TrialPayLimit
public import ProphetSecretary.Proofs.Games.TrialRound
public import ProphetSecretary.Proofs.Games.TrialCharge
public import ProphetSecretary.Proofs.Games.Prize

/-! Transfer the two trial comparisons from truncated games to the full games. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Trial
open Flow

def FiniteBound := ∀ {G F : Game} {B : ℝ} {j : ℕ} {g : ℝ → ℝ} {K : ℝ},
  regular G B → regular F B → G.active.Finite → j ∈ G.indices → Change G F j g →
  Continuous g → (∀ x ≥ 0, |g x| ≤ K) →
    pay G G F j g ≤ F.V - G.V ∧ F.V - G.V ≤ pay G F F j g

theorem infinite_bound (b : FiniteBound) {G F : Game} {j : ℕ} {μ ν : Law}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (h : G.Enlarged) (hf : F.Enlarged)
    (hJ : 0 < G.J) (hm : Integrable id μ) (hn : Integrable id ν) (hj : j ∈ G.indices)
    (hs : Shift G F j μ ν ε) (he : 0 ≤ ε) :
    pay G G F j (charge μ ν ε) ≤ F.V - G.V ∧ F.V - G.V ≤ pay G F F j (charge μ ν ε) := by
  obtain ⟨⟨B,hG⟩,hb,_⟩ := h
  obtain ⟨⟨C,hF⟩,hfb,_⟩ := hf
  have hG' := Game.Prize.widen hG (le_max_left B C)
  have hF' := Game.Prize.widen hF (le_max_right B C)
  have hJ' : 0 < F.J := hs.running.symm ▸ hJ
  let g (n : ℕ) := charge (rounded μ n) (rounded ν n) ε
  have hi : ∀ᶠ n in atTop, j ∈ (Cut.cut G n).indices := by
    filter_upwards [eventually_ge_atTop j] with n hn
    rcases hj with rfl | ⟨i,hi,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,⟨hi,hn⟩,rfl⟩
  have hcomp : ∀ᶠ n in atTop,
      pay (Cut.cut G n) (Cut.cut G n) (Cut.cut F n) j (g n) ≤ (Cut.cut F n).V - (Cut.cut G n).V ∧
      (Cut.cut F n).V - (Cut.cut G n).V ≤ pay (Cut.cut G n) (Cut.cut F n) (Cut.cut F n) j (g n) := by
    filter_upwards [hi] with n hmem
    exact b ⟨Cut.bounded hG' n,hb,hJ,Cut.positive hG' n⟩
      ⟨Cut.bounded hF' n,hfb,hJ',Cut.positive hF' n⟩ (Cut.finite G n) hmem
      (change_cut hG' hF' hm hn hj hs he n) (rounded_cont hm hn ε n) (rounded_bound hm hn he n)
  have hv := (Cut.V_tends hF hfb).sub (Cut.V_tends hG hb)
  have hlo := pay_cut (gn := g) hG j hG hb hJ rfl hF hfb (charge_cont hm hn ε)
    (rounded_cont hm hn ε) (rounded_bound hm hn he) (rounded_limit hm hn ε)
  have hhi := pay_cut (gn := g) hG j hF hfb hJ' hs.active hF hfb (charge_cont hm hn ε)
    (rounded_cont hm hn ε) (rounded_bound hm hn he) (rounded_limit hm hn ε)
  exact ⟨le_of_tendsto_of_tendsto hlo hv (hcomp.mono fun _ hh => hh.1),
    le_of_tendsto_of_tendsto hv hhi (hcomp.mono fun _ hh => hh.2)⟩

end Sharp.PS.Trial
