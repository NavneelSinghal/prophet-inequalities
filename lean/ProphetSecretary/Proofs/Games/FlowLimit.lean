module

public import ProphetSecretary.Proofs.Games.Flow
public import ProphetSecretary.Proofs.Games.SlotsForward
public import ProphetSecretary.Proofs.Games.CutOptimal
public import ProphetSecretary.Proofs.Games.FiniteTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reduction of the reverse slot comparison to a finite game with a
positive running reward. Truncating at index k retains all N slots when
N ≤ k and the first k-N background labels. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud Sharp.PS.Slots
namespace Sharp.PS.Flow
open Game

def FiniteReverse : Prop :=
  ∀ (G : Game) (ν : Law) (B : ℝ), regular G B → G.active.Finite → positiveMarks ν B →
    ∀ (m N : ℕ), 1 ≤ m → N ≤ m →
      (G.slots m N ν).V ≤ (G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)).V +
        Slots.error (B+G.J) (ν.real univ) m

variable {G : Game} {ν : Law} {B : ℝ} {m N k : ℕ}

/-- The rounded maximum is the maximum of the stream with small marks removed. -/
theorem round_maxLaw (μ : Law) [IsFiniteMeasure μ] (k : ℕ) :
    (maxLaw μ).map (Cut.rnd k) = maxLaw (μ.restrict (Ioi (Cut.cutoff k))) := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (Cut.rnd_meas k) measurableSet_Iic]
  rcases le_or_gt 0 x with hx|hx
  · have he : Cut.rnd k ⁻¹' Iic x = Iic (max x (Cut.cutoff k)) := by
      ext y
      simp only [mem_preimage,mem_Iic,Cut.rnd,le_max_iff]
      split_ifs with h
      · simp [h.not_ge]
      · simp [hx,le_of_not_gt h]
    rw [he,Slots.maxLaw_Iic μ (hx.trans (le_max_left ..)),Slots.maxLaw_Iic _ hx,
      measureReal_restrict_apply measurableSet_Ioi]
    rw [show Ioi (max x (Cut.cutoff k)) = Ioi x ∩ Ioi (Cut.cutoff k) by
      ext y; simp [max_lt_iff]]
  · rw [Slots.maxLaw_Iic_neg _ hx,show Cut.rnd k ⁻¹' Iic x = ∅ from
      eq_empty_of_forall_notMem fun y hy => hx.not_ge ((Cut.rnd_nonneg k y).trans hy),measure_empty]

private def background (G : Game) (N k : ℕ) :=
  {Cut.cut G k with active := G.active ∩ Iio (k-N)}

private theorem background_subset (G : Game) (N k : ℕ) :
    (background G N k).active ⊆ (Cut.cut G k).active :=
  fun _ hi => ⟨hi.1,lt_of_lt_of_le hi.2 (Nat.sub_le _ _)⟩

private theorem truncate_slots (G : Game) (hν : positiveMarks ν B) (hm : 1 ≤ m) (hk : N ≤ k) :
    Cut.cut (G.slots m N ν) k =
      (background G N k).slots m N (ν.restrict (Ioi (Cut.cutoff k))) := by
  have : IsFiniteMeasure ((m:ℝ≥0∞)⁻¹ • ν) :=
    ⟨(hν.smul (ENNReal.inv_lt_top.mpr (by positivity : 0 < (m:ℝ≥0∞)))).1⟩
  simp only [Cut.cut,background,slots]
  congr 1
  · ext i
    simp only [mem_inter_iff,mem_union,mem_image,mem_Iio]
    constructor
    · rintro ⟨hi|⟨j,hj,rfl⟩,hik⟩
      · exact Or.inl hi
      · exact Or.inr ⟨j,⟨hj,by omega⟩,rfl⟩
    · rintro (hi|⟨j,⟨hj,hjk⟩,rfl⟩)
      · exact ⟨Or.inl hi,by omega⟩
      · exact ⟨Or.inr ⟨j,hj,rfl⟩,by omega⟩
  · funext i
    split_ifs
    · rw [round_maxLaw,Measure.restrict_smul]
    · rfl

private theorem truncate_stream (h : G.bounded B) (hb : G.bonus = 0)
    (hν : positiveMarks ν B) (N k : ℕ) (r : ℝ) :
    ((background G N k).addStream (ENNReal.ofReal r • ν.restrict (Ioi (Cut.cutoff k)))).V ≤
      (G.addStream (ENNReal.ofReal r • ν)).V := by
  let H := G.addStream (ENNReal.ofReal r • ν)
  have hh : H.bounded B := bounded_addStream h (hν.smul ENNReal.ofReal_lt_top)
  have he : (background G N k).addStream (ENNReal.ofReal r • ν.restrict (Ioi (Cut.cutoff k))) =
      background H N k := by
    simp [background,Cut.cut,H,addStream,Measure.restrict_add,Measure.restrict_smul]
  rw [he]
  exact (V_active_mono (Cut.bounded hh k) (background_subset H N k)).trans (Cut.V_le hh hb k)

private theorem error_restrict (hν : positiveMarks ν B) (hK : 0 ≤ B+G.J) (k m : ℕ) :
    Slots.error (B+G.J) ((ν.restrict (Ioi (Cut.cutoff k))).real univ) m ≤
      Slots.error (B+G.J) (ν.real univ) m := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have hle : (ν.restrict (Ioi (Cut.cutoff k))).real univ ≤ ν.real univ := by
    rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact measureReal_mono (subset_univ _)
  unfold Slots.error
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle Real.pi_pos.le) (by positivity))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg hle _) (by positivity))

private theorem reverse_positive (hf : FiniteReverse) (h : G.bounded B) (hb : G.bonus = 0)
    (hj : 0 < G.J) (hν : positiveMarks ν B) (hm : 1 ≤ m) (hN : N ≤ m) :
    (G.slots m N ν).V ≤ (G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)).V +
      Slots.error (B+G.J) (ν.real univ) m := by
  apply le_of_tendsto (Cut.V_tends (bounded_slots h hν hm N) hb)
  filter_upwards [eventually_ge_atTop N] with k hk
  let H := background G N k
  have hr : regular H B :=
    ⟨bounded_active_subset (Cut.bounded h k) (background_subset G N k), hb,hj,Cut.positive h k⟩
  have ha : H.active.Finite := (Cut.finite G k).subset (background_subset G N k)
  have hc : positiveMarks (ν.restrict (Ioi (Cut.cutoff k))) B :=
    ⟨(Measure.restrict_le_self _).trans_lt hν.1,ae_restrict_of_ae hν.2⟩
  rw [truncate_slots G hν hm hk]
  exact (hf H _ B hr ha hc m N hm hN).trans
    (add_le_add (truncate_stream h hb hν N k _) (error_restrict hν (add_nonneg h.1 hj.le) k m))

/-- Perturbing the running reward by ε costs at most ε in each game.
The slot error is continuous in the payoff bound. -/
theorem reverse (hf : FiniteReverse) (h : G.bounded B) (hb : G.bonus = 0)
    (hν : positiveMarks ν B) (hm : 1 ≤ m) (hN : N ≤ m) :
    (G.slots m N ν).V ≤ (G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)).V +
      Slots.error (B+G.J) (ν.real univ) m := by
  let H := G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
  let L := G.slots m N ν
  let F (ε : ℝ) := H.V + Slots.error (B+(G.J+ε)) (ν.real univ) m + 2*ε
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (H.V + Slots.error (B+G.J) (ν.real univ) m)) := by
    have hc : Continuous F := by unfold F Slots.error; fun_prop
    simpa only [F,add_zero,mul_zero] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
      |>.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  have hp := add_pos_of_nonneg_of_pos h.2.1 hpos
  have he : {L with J := G.J+ε}.V ≤ {H with J := G.J+ε}.V +
      Slots.error (B+(G.J+ε)) (ν.real univ) m :=
    reverse_positive hf (bounded_J h hp.le) hb hp hν hm hN
  have hl := (abs_sub_le_iff.mp (V_change_J (bounded_slots h hν hm N) hp.le)).1
  have hh := (abs_sub_le_iff.mp (V_change_J (bounded_addStream h
    (hν.smul (r := ENNReal.ofReal ((N:ℝ)/m)) ENNReal.ofReal_lt_top)) hp.le)).2
  change L.V - {L with J := G.J+ε}.V ≤ |G.J-(G.J+ε)| at hl
  change {H with J := G.J+ε}.V - H.V ≤ |G.J-(G.J+ε)| at hh
  rw [sub_add_cancel_left,abs_neg,abs_of_pos hpos] at hl hh
  change L.V ≤ H.V + Slots.error (B+(G.J+ε)) (ν.real univ) m + 2*ε
  linarith only [he,hl,hh]

end Sharp.PS.Flow
