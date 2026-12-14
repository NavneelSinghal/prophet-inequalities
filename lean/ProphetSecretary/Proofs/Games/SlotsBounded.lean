module

public import ProphetSecretary.Proofs.Games.Slots
public import ProphetSecretary.Proofs.Games.Sample
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp

variable {G : Game} {B : ℝ} {ν : Law}

theorem positiveMarks.smul (hν : positiveMarks ν B) {r : ℝ≥0∞} (hr : r < ∞) :
    positiveMarks (r • ν) B :=
  ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hr hν.1,
    Measure.ae_smul_measure hν.2 r⟩

namespace PS.Slots

theorem maxLaw_offer (hν : positiveMarks ν B) (hB : 0 ≤ B) :
    Offer (maxLaw ν) ∧ ∀ᵐ x ∂maxLaw ν, x ≤ B := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have h0 : ∀ᵐ x ∂maxLaw ν, 0 ≤ x := by
    change ∀ᵐ x ∂(batchLaw ν).map batchMax, 0 ≤ x
    exact (ae_map_iff measurable_batchMax.aemeasurable measurableSet_Ici).mpr
      (.of_forall fun b => ((batchMax_le_iff b _).mp le_rfl).1)
  have he : ν (Ioi B) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hν.2)
    intro x hx h
    exact (not_le_of_gt hx) h.2
  have hmax : ∀ᵐ x ∂maxLaw ν, x ≤ B := by
    rw [ae_iff]
    change maxLaw ν (Iic B)ᶜ = 0
    rw [prob_compl_eq_zero_iff measurableSet_Iic, maxLaw_Iic ν hB]
    simp [measureReal_def, he]
  refine ⟨⟨inferInstance, h0, Integrable.of_bound measurable_id.aestronglyMeasurable B ?_⟩, hmax⟩
  filter_upwards [hmax, h0] with x hx hx'
  simpa [abs_of_nonneg hx'] using hx

end PS.Slots

namespace Game

theorem bounded_subset (h : G.bounded B) (S : Set ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (G.subset S s).bounded B := by
  have hν : ENNReal.ofReal s • G.ν ≤ G.ν := by
    intro A
    rw [smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hs.2)
  have hg := bounded_active_subset h (inter_subset_left (t:=S))
  refine ⟨h.1, mul_nonneg hs.1 h.2.1, hg.2.2.1, Measure.ae_smul_measure h.2.2.2.1 _,
    (hν _).trans_lt h.2.2.2.2.1, fun x hx => ?_⟩
  exact (add_le_add (hν _) le_rfl).trans_lt (hg.2.2.2.2.2 x hx)

theorem bounded_addStream (h : G.bounded B) (hν : positiveMarks ν B) :
    (G.addStream ν).bounded B := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  refine ⟨h.1, h.2.1, h.2.2.1, ae_add_measure_iff.mpr ⟨h.2.2.2.1,
    hν.2.mono fun _ hx => ⟨hx.1.le,hx.2⟩⟩, ENNReal.add_lt_top.mpr
      ⟨h.2.2.2.2.1,measure_lt_top ν _⟩, fun x hx => ?_⟩
  have he : (G.addStream ν).intensity = G.intensity + ν := by
    simp [addStream, intensity, add_right_comm]
    rfl
  rw [he, add_apply]
  exact ENNReal.add_lt_top.mpr ⟨h.2.2.2.2.2 x hx,measure_lt_top ν _⟩

theorem slots_active (G : Game) (ν : Law) (m N i : ℕ) :
    N + i ∈ (G.slots m N ν).active ↔ i ∈ G.active := by
  simp [slots]

theorem slots_law (G : Game) (ν : Law) (m N i : ℕ) :
    (G.slots m N ν).law (N+i) = G.law i := by
  simp [slots]

theorem slots_prefix (G : Game) (ν : Law) (m N : ℕ) {i : ℕ} (hi : i < N) :
    i ∈ (G.slots m N ν).active ∧ (G.slots m N ν).law i = maxLaw ((m : ℝ≥0∞)⁻¹ • ν) :=
  ⟨Or.inl hi,ite_eq_left hi⟩

/-- Adding finitely many slots preserves the tail-count condition even when
there are infinitely many pending labels and the total stream mass is infinite. -/
theorem bounded_slots (h : G.bounded B) (hν : positiveMarks ν B) {m : ℕ} (hm : 1 ≤ m)
    (N : ℕ) : (G.slots m N ν).bounded B := by
  let L := G.slots m N ν
  have hslot := PS.Slots.maxLaw_offer (hν.smul
    (ENNReal.inv_lt_top.mpr (show 0 < (m : ℝ≥0∞) by positivity))) h.1
  have hlabels : ∀ i ∈ L.active, Offer (L.law i) ∧ ∀ᵐ x ∂L.law i, x ≤ B := by
    rintro i (hi|⟨j,hj,rfl⟩)
    · rw [(G.slots_prefix ν m N hi).2]
      exact hslot
    · rw [slots_law]
      exact h.2.2.1 j hj
  refine ⟨h.1,h.2.1,hlabels,h.2.2.2.1,h.2.2.2.2.1,fun x hx => ?_⟩
  let f (H : Game) (i : ℕ) :=
    (if i ∈ H.active then (H.law i).restrict (Ioi 0) else (0 : Law)) (Ioi x)
  have fshift (i : ℕ) : f L (i+N) = f G i := by
    simp only [f, L, Nat.add_comm i N, slots_active, slots_law]
  have htail : G.ν (Ioi x) + ∑' i, f G i < ∞ := by
    simpa only [intensity, add_apply, Measure.sum_apply _ measurableSet_Ioi, f]
      using h.2.2.2.2.2 x hx
  change L.intensity (Ioi x) < ∞
  rw [intensity, add_apply, Measure.sum_apply _ measurableSet_Ioi]
  change G.ν (Ioi x) + ∑' i, f L i < ∞
  rw [← Summable.sum_add_tsum_nat_add' (f:=f L) (k:=N) CompleteLattice.summable]
  simp_rw [fshift]
  rw [add_left_comm]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr ?_, htail⟩
  intro i hi
  have hi' := (G.slots_prefix ν m N (Finset.mem_range.mp hi)).1
  have := (hlabels i hi').1.1
  unfold f
  rw [ite_eq_left hi']
  exact measure_lt_top _ _

end Game

end Sharp
