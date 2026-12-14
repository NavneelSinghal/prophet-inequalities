module

public import ProphetSecretary.Proofs.Games.MomentVarianceFinite
public import ProphetSecretary.Proofs.Games.MomentVarianceLimit
public import ProphetSecretary.Proofs.Games.MomentVarianceStream
public import ProphetSecretary.Proofs.Games.MomentVarianceSaved
public import ProphetSecretary.Proofs.Games.MomentVarianceCount
public import ProphetSecretary.Proofs.Games.MomentLabelJump
public import ProphetSecretary.Proofs.Games.MomentLaw
public import ProphetSecretary.Proofs.Games.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game
variable {G : Game} {E : Normal} {B h u v : ℝ} {μ : Law}

/-! cap.tex:462–558. For any finite family of sources containing
the stream, the squared shortfall comparison bounds the sum of
the expected squared jumps and the savings on selection. Calibration
bounds each jump term below. Summing the resulting tail integrals
and applying the union bound gives the prophet's shortfall variance. -/

theorem partial_bound (hE : E.valid) (hh : 0 ≤ h) (U : Finset E.G.indices)
    (hu : (⟨0,mem_insert _ _⟩ : E.G.indices) ∈ U) :
    2*E.G.A 0 h + (∑ j ∈ U, target E.G h j.val) ≤ h^2 := by
  let V := U.image Subtype.val
  let A := (V.erase 0).image Nat.pred
  have hv : 0 ∈ V := Finset.mem_image_of_mem Subtype.val hu
  have ha : ↑A ⊆ E.G.active := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨⟨j,hindex⟩,_,rfl⟩ := Finset.mem_image.mp hj
    change j ≠ 0 at hn
    change j.pred ∈ E.G.active
    rcases hindex with hz|⟨k,hk,hz⟩
    · exact (hn hz).elim
    rw [← hz]
    exact hk
  have he : A.image Nat.succ = V.erase 0 := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      rw [Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1)]
      exact hk
    intro hj
    exact Finset.mem_image.mpr ⟨j.pred,Finset.mem_image_of_mem Nat.pred hj,
      Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)⟩
  have hs : (∑ j ∈ U, target E.G h j.val) = target E.G h 0 +
      ∑ i ∈ A, target E.G h (i+1) := by
    calc
      _ = ∑ j ∈ V, target E.G h j := (Finset.sum_image Subtype.val_injective.injOn).symm
      _ = target E.G h 0 + ∑ j ∈ V.erase 0, target E.G h j := by
        rw [add_comm,Finset.sum_erase_add _ _ hv]
      _ = _ := by rw [← he, Finset.sum_image Nat.succ_injective.injOn]
  rw [hs]
  exact variance_limit finite_variance hE hh A ha

theorem jump_lower (hE : E.valid) (hh : 0 ≤ h) (j : E.G.indices) :
    2*c*(∫ u in (0:ℝ)..h, (E.G.marks j.val).real (Ioi u) * E.G.excess 0 u) ≤
      part E.G j.val (jumps E.G h j.val) := by
  rcases j with ⟨j,hj⟩
  rcases hj with rfl|⟨i,hi,rfl⟩
  · exact stream_jump_lower hE hh
  exact label_jump_lower hE hh hi

theorem variance_verified (E : Normal) (hE : E.valid) : variance_bound E.G := by
  intro h hh
  obtain ⟨L,hs,hle⟩ := sum_tail hE hh
  have hsum := hs.add (saved_eq hE hh)
  have hw : L + (h^2 - ∫ w, pos (h-amount (E.G.picked w))^2 ∂E.G.sample) ≤
      h^2 - 2*E.G.A 0 h := by
    refine le_of_tendsto hsum ?_
    let z : E.G.indices := ⟨0,mem_insert _ _⟩
    filter_upwards [eventually_ge_atTop ({z} : Finset E.G.indices)] with U hu
    have hu' := partial_bound hE hh U (hu (Finset.mem_singleton_self z))
    refine le_trans (Finset.sum_le_sum (g:=fun j => target E.G h j.val)
      (fun j _ => add_le_add (jump_lower hE hh j) le_rfl)) ?_
    exact le_sub_iff_add_le'.mpr hu'
  rw [← variance_identity hE hh]
  linarith only [hle,hw]

end Sharp.PS.Moment

