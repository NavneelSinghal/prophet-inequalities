module

public import ProphetSecretary.Proofs.Games.NextPolicyScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rejecting the first event removes its label. Each later offer then
faces the same continuation value in the original and the rescaled clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

private theorem remaining_eq {a : Event} (ha : a.1 ∈ Ioc (0:ℝ) 1) :
    remaining a = 1-a.1 := by
  rw [remaining,min_eq_right (sub_le_self _ ha.1.le),max_eq_right (sub_nonneg.mpr ha.2)]

theorem price_rest (G : Game) {e : Event} (ht : e.1 ∈ Ioo (0:ℝ) 1) :
    G.price ∅ e = (rest G e).V := by
  rw [price,remaining_eq ⟨ht.1,ht.2.le⟩,v,rest]
  apply congrArg Game.V
  simp only [Game.subset,without,inter_univ]
  congr 1
  ext i
  simp

theorem price_advance (G : Game) {e a : Event} (ht : e.1 ∈ Ioo (0:ℝ) 1)
    (ha : a.1 ∈ Ioc (0:ℝ) 1) (H : Set Event) :
    G.price (insert e (advance e.1 '' H)) (advance e.1 a) = (rest G e).price H a := by
  have hp := sub_pos.mpr ht.2
  have hu : (advance e.1 a).1 ∈ Ioc (0:ℝ) 1 := by
    refine ⟨add_pos ht.1 (mul_pos hp ha.1),?_⟩
    change e.1+(1-e.1)*a.1 ≤ 1
    linarith only [mul_le_of_le_one_right hp.le ha.2]
  have he : 1-(advance e.1 a).1 = (1-a.1)*(1-e.1) := by
    simp only [advance]
    ring
  rw [price,price,remaining_eq hu,remaining_eq ha,he,v,v]
  apply congrArg Game.V
  simp only [Game.subset,rest,without,inter_univ,ENNReal.ofReal_mul (sub_nonneg.mpr ha.2),
    mul_smul,mul_assoc]
  congr 1
  ext i
  simp only [mem_inter_iff,mem_ofPred_eq,forall_mem_insert,forall_mem_image,advance,source]
  tauto

theorem score_optimal (G : Game) {e : Event} (ht : e.1 ∈ Ioo (0:ℝ) 1)
    {E : Set Event} (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) (u : ℝ)
    (hr : ¬G.optimal u ∅ e) :
    G.score (first (eligible G.optimal u (insert e (advance e.1 '' E)))) =
      G.J * e.1 + (rest G e).score (first (eligible (rest G e).optimal u E)) := by
  have he : eligible (follows e G.optimal) u E = eligible (rest G e).optimal u E := by
    ext a
    simp only [eligible,mem_ofPred_eq,follows,optimal]
    refine and_congr_right fun ha => ?_
    rw [price_advance G ht (hE _ ha),and_iff_right (hE _ ha).1]
    rfl
  rw [score_follows G ht hE hr,he]

end Sharp.PS.Next
