module

public import ProphetSecretary.Proofs.Games.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Round small label amounts down to zero, omit labels with large indices,
and keep the first finitely many positive mark bands, as in at:universal.
The labels and bands are truncated along the same sequence. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game

variable {G : Game} {B : ℝ} {ν : Law}

def cutoff (m : ℕ) := 1/((m:ℝ)+1)

theorem cutoff_pos (m : ℕ) : 0 < cutoff m := by unfold cutoff; positivity

theorem cutoff_tendsto : Tendsto cutoff atTop (𝓝 0) :=
  (tendsto_atTop_mono (f:=fun m : ℕ => (m:ℝ)) (g:=fun m => (m:ℝ)+1)
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).const_div_atTop _

def rnd (m : ℕ) (x : ℝ) := if cutoff m < x then x else 0

theorem rnd_meas (m : ℕ) : Measurable (rnd m) :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem rnd_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : rnd m x ≤ x := by
  unfold rnd; split <;> simp [hx]

theorem rnd_nonneg (m : ℕ) (x : ℝ) : 0 ≤ rnd m x := by
  unfold rnd; split
  next h => exact (cutoff_pos _).le.trans h.le
  exact le_rfl

def cut (G : Game) (m : ℕ) : Game :=
  {G with active := G.active ∩ Iio m
          law := fun i => (G.law i).map (rnd m)
          ν := G.ν.restrict (Ioi (cutoff m))}

theorem finite (G : Game) (m : ℕ) : (cut G m).active.Finite :=
  (finite_Iio m).subset inter_subset_right

theorem positive (h : G.bounded B) (m : ℕ) : positiveMarks (cut G m).ν B := by
  refine ⟨?_,?_⟩
  · rw [cut,Measure.restrict_apply_univ]
    exact (stream_le_intensity G _).trans_lt (h.2.2.2.2.2 _ (cutoff_pos m))
  · filter_upwards [ae_restrict_mem (μ:=G.ν) (measurableSet_Ioi (a:=cutoff m)),
      ae_restrict_of_ae h.2.2.2.1] with x hx hb
    exact ⟨(cutoff_pos _).trans hx,hb.2⟩

theorem bounded (h : G.bounded B) (m : ℕ) : (cut G m).bounded B := by
  have hn := positive h m
  have hf : IsFiniteMeasure (cut G m).ν := ⟨hn.1⟩
  have ho (i) (hi : i ∈ (cut G m).active) :
      Offer ((cut G m).law i) ∧ ∀ᵐ x ∂(cut G m).law i, x ≤ B := by
    obtain ⟨⟨hi',ha,_⟩,hb⟩ := h.2.2.1 i hi.1
    have him : IsProbabilityMeasure ((cut G m).law i) :=
      (Measure.isProbabilityMeasure_map_iff (rnd_meas m).aemeasurable).mpr hi'
    have hlo : ∀ᵐ x ∂(cut G m).law i, 0 ≤ x :=
      (ae_map_iff (rnd_meas m).aemeasurable measurableSet_Ici).mpr (.of_forall (rnd_nonneg m))
    have hhi : ∀ᵐ x ∂(cut G m).law i, x ≤ B := by
      apply (ae_map_iff (rnd_meas m).aemeasurable measurableSet_Iic).mpr
      filter_upwards [ha,hb] with x hx hu
      exact (rnd_le _ hx).trans hu
    refine ⟨⟨him,hlo,(integrable_const B).mono' measurable_id.aestronglyMeasurable ?_⟩,hhi⟩
    filter_upwards [hlo,hhi] with x hx hu
    simpa [Real.norm_eq_abs,abs_of_nonneg hx]
  refine ⟨h.1,h.2.1,ho,hn.2.mono fun _ hx => ⟨hx.1.le,hx.2⟩,measure_lt_top _ _,fun x hx => ?_⟩
  rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi]
  refine ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,?_⟩
  rw [tsum_eq_sum (s:=(finite G m).toFinset) (fun i hi => by
    rw [ite_eq_right (by simpa using hi : i ∉ (cut G m).active)]; simp)]
  refine ENNReal.sum_lt_top.mpr fun i hi => ?_
  have hi' : i ∈ (cut G m).active := by simpa using hi
  have := (ho i hi').1.1
  rw [ite_eq_left hi']
  exact measure_lt_top _ _


theorem mem_band_gt {y : ℝ} {k : ℕ} (hy : y ∈ band k) (m : ℕ) :
    cutoff m < y ↔ 0 < k ∧ k ≤ m+1 := by
  cases k with
  | zero =>
    have : y = 0 := hy
    simp [this,(cutoff_pos m).not_gt]
  | succ k =>
    obtain ⟨hp,he⟩ := (mem_band_succ_iff _).mp hy
    rw [cutoff,one_div_lt (by positivity) hp,← he, Nat.succ_le_succ_iff,
      and_iff_right (Nat.succ_pos _), ← Nat.lt_succ_iff, Nat.floor_lt (by positivity),Nat.cast_succ]

theorem band_eq (G : Game) (m k : ℕ) :
    (cut G m).ν.restrict (band k) =
    if 0 < k ∧ k ≤ m+1 then G.ν.restrict (band k) else 0 := by
  simp only [cut,Measure.restrict_restrict (band_measurable k)]
  split_ifs with h
  · rw [inter_eq_left.mpr (fun _ hy => (mem_band_gt hy m).mpr h)]
  · rw [show band k ∩ Ioi (cutoff m) = ∅ from eq_empty_of_forall_notMem
          (fun _ hy => h ((mem_band_gt hy.1 m).mp hy.2)),Measure.restrict_empty]

def mark (m i : ℕ) := if i < m then rnd m else fun _ => (0:ℝ)

theorem mark_meas (m i : ℕ) : Measurable (mark m i) := by
  unfold mark
  split
  · exact rnd_meas _
  · exact measurable_const

theorem clock_map (h : G.bounded B) (m i : ℕ) :
    MeasurePreserving (Prod.map id (mark m i)) (G.clocks i) ((cut G m).clocks i) := by
  have h0 : IsProbabilityMeasure (if i ∈ G.active then G.law i else Measure.dirac 0) := by
    split_ifs with hi
    · exact (h.2.2.1 i hi).1.1
    · infer_instance
  refine ⟨measurable_id.prodMap (mark_meas m i),?_⟩
  rw [clocks,← Measure.map_prod_map _ _ measurable_id (mark_meas m i),Measure.map_id]
  congr 1
  by_cases hi : i < m
  · by_cases ha : i ∈ G.active
    · simp [cut,mark,hi,ha]
    · simp [cut,ha,mark,hi,Measure.map_dirac,rnd,(cutoff_pos m).not_gt]
  · simp [cut,hi,mark,Measure.map_const]

theorem mapFamily {α : Type} [MeasurableSpace α] {μ ρ : ℕ → Measure α}
    [∀ i, IsProbabilityMeasure (μ i)] {f : ℕ → α → α}
    (h : ∀ i, MeasurePreserving (f i) (μ i) (ρ i)) :
    MeasurePreserving (fun w i => f i (w i)) (Measure.infinitePi μ) (Measure.infinitePi ρ) := by
  refine ⟨Measurable.of_eval fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
  rw [Measure.infinitePi_map_pi μ (fun i => (h i).measurable)]
  exact congrArg Measure.infinitePi (funext fun i => (h i).map_eq)

def emptyBatch (b : Batch) : Batch := (0, fun i => ((b.2 i).1,0))

theorem empty_map (ν : Law) [IsFiniteMeasure ν] :
    MeasurePreserving emptyBatch (batchLaw ν) (batchLaw 0) := by
  have hp : MeasurePreserving (fun _ : ℕ => (0:ℕ))
      (poissonMeasure (ν univ).toNNReal) (poissonMeasure ((0:Law) univ).toNNReal) := by
    refine ⟨measurable_const,?_⟩
    have hz : ∀ᵐ j ∂poissonMeasure 0, j = 0 := by
      change (poissonMeasure 0) ({0} : Set ℕ)ᶜ = 0
      rw [prob_compl_eq_zero_iff (measurableSet_singleton _)]
      simp [poissonMeasure_singleton]
    have he := Measure.map_congr (mβ:=inferInstance) (show id =ᵐ[poissonMeasure 0] fun _ => (0:ℕ) from hz)
    simpa [Measure.map_const] using he.symm
  have hq : MeasurePreserving (Prod.map id (fun _ : ℝ => (0:ℝ)))
      (uniform.prod (normalize ν)) (uniform.prod (normalize 0)) := by
    apply (MeasurePreserving.id uniform).prod
    exact ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul];simp [normalize]⟩
  exact hp.prod (mapFamily (μ:=fun _ => uniform.prod (normalize ν))
    (ρ:=fun _ => uniform.prod (normalize 0)) (fun _ => hq))



def batch (m k : ℕ) := if 0 < k ∧ k ≤ m+1 then id else emptyBatch

theorem batch_map (h : G.bounded B) (m k : ℕ) :
    MeasurePreserving (batch m k) (G.batches k) ((cut G m).batches k) := by
  have := band_finite h k
  rw [batches,batches,band_eq,batch]
  split
  · exact MeasurePreserving.id _
  · exact empty_map _

def out (m : ℕ) (w : Sample) : Sample :=
  (fun i => Prod.map id (mark m i) (w.1 i),fun k => batch m k (w.2 k))

theorem out_map (h : G.bounded B) (m : ℕ) :
    MeasurePreserving (out m) G.sample (cut G m).sample := by
  have := clocks_prob h
  have := batches_prob h
  exact (mapFamily (clock_map h m)).prod (mapFamily (batch_map h m))

theorem cloud_band (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k := by
  refine ae_all_iff.mpr fun k => ?_
  have := band_finite h k
  exact (batch_marginal h k).quasiMeasurePreserving.ae
    (cloud_ae (ae_restrict_mem (band_measurable k)))

theorem stream_out (w : Sample)
    (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k) (m : ℕ) :
    stream (out m w) = {p ∈ stream w | cutoff m < p.2} := by
  ext p
  constructor
  · intro hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    change p ∈ cloud (batch m k (w.2 k)) at hk
    unfold batch at hk
    split at hk
    next ht => exact ⟨mem_iUnion.mpr ⟨k,hk⟩,(mem_band_gt (hw _ _ hk) _).mpr ht⟩
    next => simp [cloud,emptyBatch] at hk
  · rintro ⟨hp,ht⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    refine mem_iUnion.mpr ⟨k,?_⟩
    change p ∈ cloud (batch m k (w.2 k))
    rwa [batch,ite_eq_left ((mem_band_gt (hw _ _ hk) _).mp ht)]


end Sharp.PS.Cut
