module

public import ProphetSecretary.Proofs.Games.SlotsStream
public import ProphetSecretary.Proofs.Games.SlotsLimit
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp

variable {G : Game} {B : ℝ} {ν : Law}

namespace Game

theorem V_scaledStream_of_le (h : G.bounded B) (hν : positiveMarks ν B) (hb : G.bonus = 0)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    |(G.addStream (ENNReal.ofReal r • ν)).V - (G.addStream (ENNReal.ofReal s • ν)).V|
      ≤ (B+G.J) * ν.real univ * |r-s| := by
  let H := G.addStream (ENNReal.ofReal r • ν)
  have he : H.addStream (ENNReal.ofReal (s-r) • ν) = G.addStream (ENNReal.ofReal s • ν) := by
    simp only [H, addStream,add_assoc, ← add_smul, ← ENNReal.ofReal_add hr (sub_nonneg.mpr hrs),
      add_sub_cancel]
  rw [← he,abs_sub_comm,abs_sub_comm r s,abs_of_nonneg (sub_nonneg.mpr hrs)]
  refine (V_addStream (bounded_addStream h (hν.smul ENNReal.ofReal_lt_top))
    (hν.smul ENNReal.ofReal_lt_top) hb).trans_eq ?_
  simp only [measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (sub_nonneg.mpr hrs),addStream]
  ring

theorem V_scaledStream (h : G.bounded B) (hν : positiveMarks ν B) (hb : G.bonus = 0)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |(G.addStream (ENNReal.ofReal r • ν)).V - (G.addStream (ENNReal.ofReal s • ν)).V|
      ≤ (B+G.J) * ν.real univ * |r-s| := by
  rcases le_total r s with hle|hle
  · exact V_scaledStream_of_le h hν hb hr hle
  · rw [abs_sub_comm, abs_sub_comm r s]
    exact V_scaledStream_of_le h hν hb hs hle

end Game

namespace PS.Slots
open Game

/-- All conclusions of Lemma lem:slots in ps/limits.tex from the fixed-m online comparison.
In particular, convergence uses the same background in both games and
averages over the unconditional law of the pending clocks. -/
theorem of_online_bound (G : Game) (ν : Law) (B : ℝ) (hν : positiveMarks ν B)
    (hG : G.bounded B) (h0 : G.bonus = 0) (s : ℝ) (hs : s ∈ Ioc 0 1)
    (ho : online_bound (G.subset G.active s) ν (B+G.J)) :
    let F := G.subset G.active s
    (∀ (m N : ℕ), 1 ≤ m → N ≤ m →
      let S := F.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
      let L := F.slots m N ν
      let γ := ν.real univ
      maxLaw (ENNReal.ofReal ((N:ℝ)/m) • ν) =
        (Measure.pi (fun _ : Fin N => maxLaw ((m : ℝ≥0∞)⁻¹ • ν))).map
          (fun x => sSup (insert 0 (range x))) ∧
      S.sample.map S.M = L.sample.map L.M ∧
      |S.V-L.V| ≤ (B+G.J)*(Real.pi*γ/(2*sqrt m)+γ^2/(2*m))) ∧
    Tendsto (F.slotError ν s) atTop (𝓝 0) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have hF := bounded_subset hG G.active (s:=s) ⟨hs.1.le,hs.2⟩
  refine ⟨fun m N hm hN => ⟨maxLaw_eq ν m N hm, maximum_eq hF hν m N hm, ho m N hm hN⟩,
    slotError_tendsto ⟨hs.1.le,hs.2⟩ (add_nonneg hG.1 hG.2.1) ho ?_⟩
  intro r hr
  refine (V_scaledStream hF hν h0 hr.1 hs.1.le).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_of_le_one_left hG.2.1 hs.2)) measureReal_nonneg) (abs_nonneg _)

end PS.Slots

end Sharp
