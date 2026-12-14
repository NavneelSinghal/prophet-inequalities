module

public import ProphetSecretary.Proofs.Games.NormalUnits

/-! Extend the change of units from finite pending sets to the full game. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

private theorem finite_lower {G : Game} {B : ℝ} (h : Flow.regular G B) (m : ℕ) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ G.active ∧ (Cut.cut G m).V ≤ Flow.continuation G S 1 := by
  refine ⟨(Cut.finite G m).toFinset,?_,?_⟩
  · intro j hj
    exact ((Cut.finite G m).mem_toFinset.mp hj).1
  · have hh := (Cut.v_estimate h.1 h.2.1 (Cut.cut G m).active
      (right_mem_Icc.mpr zero_le_one) m).1
    rw [Flow.continuation,Set.Finite.coe_toFinset]
    have he (D : Game) : D.v D.active 1 = D.V := by simp [v,Game.subset]
    rwa [he] at hh

private theorem finite_upper {G : Game} {B : ℝ} (h : Flow.regular G B) (S : Finset ℕ) :
    Flow.continuation G S 1 ≤ G.V := by
  have he : G.v univ 1 = G.V := by simp [v,Game.subset]
  exact (v_mono h.1 (right_mem_Icc.mpr zero_le_one) (subset_univ (S : Set ℕ))).trans_eq he

theorem units_V {G : Game} {i : ℕ} {B k : ℝ} (h : Flow.regular G B)
    (hf : Flow.regular (units G i k) (k*B)) (hk : 0 < k)
    (he : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ (units G i k).active → ∀ s ∈ Ioc (0:ℝ) 1,
      Flow.continuation (units G i k) S s =
        k * Flow.continuation G (S.map (Equiv.swap 0 i).toEmbedding) s) :
    (units G i k).V = k * G.V := by
  have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  apply le_antisymm
  · apply le_of_tendsto (Cut.V_tends hf.1 hf.2.1)
    filter_upwards with m
    obtain ⟨S,hS,hl⟩ := finite_lower hf m
    rw [he S hS 1 h1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (finite_upper h _) hk.le)
  · apply le_of_tendsto ((Cut.V_tends h.1 h.2.1).const_mul k)
    filter_upwards with m
    obtain ⟨S,hS,hl⟩ := finite_lower h m
    let T := S.map (Equiv.swap 0 i).toEmbedding
    have hT : (T : Set ℕ) ⊆ (units G i k).active := by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
      simpa [units] using hS ha
    have hback : T.map (Equiv.swap 0 i).toEmbedding = S := by
      ext j
      simp [T]
    have hv := he T hT 1 h1
    rw [hback] at hv
    exact (mul_le_mul_of_nonneg_left hl hk.le).trans (hv.ge.trans (finite_upper hf _))

end Sharp.PS.Normalize
