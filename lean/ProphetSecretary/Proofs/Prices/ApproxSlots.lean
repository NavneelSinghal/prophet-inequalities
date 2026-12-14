module

public import ProphetSecretary.Proofs.Prices.ApproxTailValue
public import ProphetSecretary.Proofs.Prices.ApproxRelabel
public import ProphetSecretary.Proofs.Extremal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the pending slots with a stream of the same mass, then
adjust that mass to the actual remaining time. Both discrepancies are
controlled by the slot count, independently of the old label clocks. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

variable {E : Normal} {n : ℕ}

variable {G : Game} {ν : Law} {B r s : ℝ}

private def emptyChance (G : Game) := (G.sample.map G.M).real (Iic 0)

private theorem chance_scale (h : G.bounded B) (h0 : G.ν = 0)
    (hv : positiveMarks ν B) (hr : 0 ≤ r) :
    emptyChance (G.addStream (ENNReal.ofReal r • ν)) =
      exp (-r*ν.real univ) * emptyChance G := by
  have ht := hv.smul (r:=ENNReal.ofReal r) ENNReal.ofReal_lt_top
  have hz : positiveMarks G.ν B := by rw [h0]; simp [positiveMarks]
  have hu : positiveMarks (G.addStream (ENNReal.ofReal r • ν)).ν B := by
    simpa only [addStream,h0,zero_add] using ht
  unfold emptyChance
  rw [← fail_full (bounded_addStream h ht) hu,← fail_full h hz]
  simp only [fail,
    addStream,h0,zero_add,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr]
  simp

private theorem slot_chance (h : G.bounded B) (h0 : G.ν = 0)
    (hv : positiveMarks ν B) (hn : 1 ≤ n) (N : ℕ) (hs : 0 ≤ s) :
    |emptyChance (G.slots n N ν) - emptyChance (G.addStream (ENNReal.ofReal s • ν))| ≤
      ν.real univ * |(N:ℝ)/n - s| := by
  have he := Slots.maximum_eq h hv n N hn
  have he' : emptyChance (G.slots n N ν) =
      emptyChance (G.addStream (ENNReal.ofReal ((N:ℝ)/n) • ν)) :=
    congrArg (fun μ : Law => μ.real (Iic 0)) he.symm
  have := (Measure.isProbabilityMeasure_map_iff G.measurable_M.aemeasurable).mpr (sample_prob h)
  have hc : emptyChance G ∈ Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  rw [he',chance_scale h h0 hv (by positivity),chance_scale h h0 hv hs,← sub_mul,abs_mul,
    abs_of_nonneg hc.1,show -((N:ℝ)/n) * ν.real univ = -(N:ℝ) * ν.real univ / n by ring]
  exact (mul_le_of_le_one_right (abs_nonneg _) hc.2).trans
    (Slots.no_success_le measureReal_nonneg hs N n)

private theorem slot_value (h : G.bounded B) (hb : G.bonus = 0)
    (hv : positiveMarks ν B) (hn : 1 ≤ n) {N : ℕ} (hN : N ≤ n) (hs : 0 ≤ s) :
    |(G.slots n N ν).V - (G.addStream (ENNReal.ofReal s • ν)).V| ≤
      Slots.error (B+G.J) (ν.real univ) n + (B+G.J) * ν.real univ * |(N:ℝ)/n - s| := by
  have ho := ((PS.slots G ν B hv h hb 1 ⟨zero_lt_one,le_rfl⟩).1 n N hn hN).2.2
  have he : G.subset G.active 1 = G := by simp [Game.subset]
  rw [he] at ho
  exact (abs_sub_le _ (G.addStream (ENNReal.ofReal ((N:ℝ)/n) • ν)).V _).trans
    (add_le_add ((abs_sub_comm _ _).trans_le ho) (V_scaledStream h hv hb (by positivity) hs))

def slotTimes (n : ℕ) (z : Sample × Sample) : Fin n → ℝ := fun i => (z.1.1 i).1

def discrepancy (E : Normal) (s : ℝ) (n : ℕ) (t : Fin n → ℝ) :=
  Slots.error (E.G.V+s) E.γ n + (E.G.V+s+1)*E.γ*|(clockCount n s t : ℝ)/n - s|

theorem slot_le (h : E.valid) (hn : 1 ≤ n) (hs : s ∈ Ioc 0 1) (z : Sample × Sample)
    (hz : ∀ k : ℕ, (z.1.1 (n+k)).1 = (z.2.1 k).1) :
    |Prices.price (approx E n) s z.1 - Prices.price (stage E n) s z.2| +
    |probLeft (approx E n) s z.1 - probLeft (stage E n) s z.2| ≤
      discrepancy E s n (slotTimes n z) := by
  let T := (base E n).pending z.2 (1-s)
  let H := (base E n).subset T s
  let N := clockCount n s (slotTimes n z)
  let L := approx E n
  let A := L.subset (L.pending z.1 (1-s)) s
  let D := H.slots n N E.ordinary.ν
  let R := H.addStream (ENNReal.ofReal s • E.ordinary.ν)
  have hi := Ioc_subset_Icc_self hs
  have hb : H.bounded E.G.V := bounded_subset (base_bound h n) T hi
  have hj : H.J = s := by change s * E.G.J = s; rw [h.2.1,mul_one]
  have hv := positive h
  have he : (base E n).pending (fun k => z.1.1 (n+k),z.1.2) (1-s) = T := by
    ext k
    simp only [T,Game.pending,mem_ofPred_eq,hz]
  have hr := relabel (base_bound h n) (base_finite E n) h.1.1.2.1 rfl hv n hn s hs z.1
  dsimp only at hr
  rw [he] at hr
  have hr' : A.V = D.V ∧ A.sample.map A.M = D.sample.map D.M := hr
  have hR : (stage E n).subset T s = R := stage_subset E n s z.2
  have hl : positiveMarks (approx E n).ν E.G.V := by
    change positiveMarks 0 _
    simp [positiveMarks]
  have hl' : positiveMarks (stage E n).ν E.G.V := by rw [stage_stream]; exact hv
  have qa : probLeft (approx E n) s z.1 = emptyChance D :=
    (fail_eq (approx_bound h hn) hl (S:=L.pending z.1 (1-s)) (fun _ hi => hi.1) hi).trans
      (congrArg (fun μ : Law => μ.real (Iic 0)) hr'.2)
  have qr : probLeft (stage E n) s z.2 = emptyChance R := by
    change fail (stage E n) T s = _
    rw [fail_eq (S:=T) (stage_bound h n) hl' (fun _ hi => hi.1) hi,hR]
    rfl
  rw [qa,qr]
  change |A.V - ((stage E n).subset T s).V| + |emptyChance D - emptyChance R| ≤ _
  rw [hR,hr'.1]
  have hprice := slot_value hb h.1.1.2.1 hv hn (Slots.clockCount_le s (slotTimes n z)) hs.1.le
  have h0 : H.ν = 0 := smul_zero _
  have hchance := slot_chance hb h0 hv hn N hs.1.le
  refine (add_le_add hprice hchance).trans_eq ?_
  rw [hj]
  change _ = Slots.error (E.G.V+s) (E.ordinary.ν.real univ) n +
    (E.G.V+s+1)*(E.ordinary.ν.real univ)*|(N:ℝ)/n - s|
  dsimp only [N]
  ring

end Sharp.Prices.Approx
