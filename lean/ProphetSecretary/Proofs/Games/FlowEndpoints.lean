module

public import ProphetSecretary.Proofs.Games.FlowState

/-! Regularity of both games and the two endpoint values in the
comparison between slots and an added stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Flow
open Game

variable {G : Game} {ν : Law} {B : ℝ} {m N : ℕ}

theorem regular_slots (h : regular G B) (hν : positiveMarks ν B) (hm : 1 ≤ m) (N : ℕ) :
    regular (G.slots m N ν) B :=
  ⟨bounded_slots h.1 hν hm N,h.2⟩

theorem regular_right (h : regular G B) (hν : positiveMarks ν B) (m N : ℕ) :
    regular (right G ν m N) B := by
  have hp := hν.smul (r := ENNReal.ofReal ((N:ℝ)/m)) ENNReal.ofReal_lt_top
  refine ⟨bounded_addStream h.1 hp,h.2.1,h.2.2.1,?_,ae_add_measure_iff.mpr ⟨h.2.2.2.2,hp.2⟩⟩
  rw [right,addStream,add_apply]
  exact ENNReal.add_lt_top.mpr ⟨h.2.2.2.1,hp.1⟩

theorem back_sub {S : State} (hS : (S : Set ℕ) ⊆ (G.slots m N ν).active) :
    (back N S : Set ℕ) ⊆ G.active := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hj,hN⟩ := Finset.mem_filter.mp hj
  rw [← slots_active G ν m N, Nat.add_sub_of_le hN]
  exact hS hj

theorem back_active {A : State} (ha : (A : Set ℕ) = (G.slots m N ν).active) :
    (back N A : Set ℕ) = G.active := by
  refine Set.Subset.antisymm (back_sub ha.subset) ?_
  intro i hi
  have hj : N+i ∈ (A : Set ℕ) := ha.symm ▸ (slots_active G ν m N i).mpr hi
  exact Finset.mem_image.mpr ⟨N+i,Finset.mem_filter.mpr ⟨hj,Nat.le_add_right _ _⟩,
    Nat.add_sub_cancel_left _ _⟩

/-- At time zero with no pending labels, the two games have identical
sample and payoff laws, regardless of their inactive label laws. -/
theorem deficit_zero (G : Game) (ν : Law) (m N : ℕ) : deficit G ν m N ∅ 0 = 0 := by
  have he : continuation (G.slots m N ν) ∅ 0 =
      continuation (right G ν m N) (back N ∅) 0 := by
    simp [continuation,v,subset,back,slots,right,addStream,V,Legal,value,play,sample,events,score]
    rfl
  simp [deficit,difference,he,pos]

theorem deficit_one {A : State} (ha : (A : Set ℕ) = (G.slots m N ν).active) :
    deficit G ν m N A 1 = pos ((G.slots m N ν).V - (right G ν m N).V) := by
  have hb : (back N A : Set ℕ) = (right G ν m N).active :=
    back_active (G := G) (ν := ν) (m := m) ha
  simp [deficit,difference,continuation,v,subset,ha,hb]

end Sharp.PS.Flow
