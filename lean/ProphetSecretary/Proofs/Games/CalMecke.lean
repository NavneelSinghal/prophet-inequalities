module

public import ProphetSecretary.Proofs.Games.Refresh
import ProphetSecretary.Proofs.Games.SlotsMaximum
import ProphetSecretary.Proofs.IID.Insertion

/-! Mecke's identity for the full banded sample. Independently resample
one batch, keep the remaining offers fixed and use finite Poisson insertion.
The band intensities then sum to the original stream intensity. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Cal
open Game

def point (p : ℝ × ℝ) : Event := (p.1,0,p.2)

def streamSum (w : Sample) (f : Event → ℝ≥0∞) :=
  ∑' k : ℕ, ∑ i ∈ Finset.range (w.2 k).1, f (point ((w.2 k).2 i))

variable {G : Game} {B : ℝ} {F : Set Event → Event → ℝ≥0∞}

private def part (G : Game) (F : Set Event → Event → ℝ≥0∞) (k : ℕ) (w : Sample) :=
  ∑ i ∈ Finset.range (w.2 k).1, F (G.events w) (point ((w.2 k).2 i))

private theorem point_meas : Measurable point :=
  measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

private theorem part_meas (hf : Measurable (fun z : Sample × Event => F (G.events z.1) z.2))
    (k : ℕ) : Measurable (part G F k) := by
  let f (i : ℕ) (w : Sample) := F (G.events w) (point ((w.2 k).2 i))
  have hk : Measurable (fun w : Sample => w.2 k) := (measurable_pi_apply k).comp measurable_snd
  have hm (i : ℕ) : Measurable (f i) :=
    hf.comp (measurable_id.prodMk (point_meas.comp ((measurable_pi_apply i).comp hk.snd)))
  have hs : Measurable (fun z : ℕ × Sample => ∑ i ∈ Finset.range z.1, f i z.2) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_fun_sum (Finset.range n) (f:=f) fun i _ => hm i
  exact hs.comp (hk.fst.prodMk measurable_id)

theorem streamSum_meas (hf : Measurable (fun z : Sample × Event => F (G.events z.1) z.2)) :
    Measurable (fun w => streamSum w (F (G.events w))) :=
  Measurable.tsum (part_meas hf)

private def resample (k : ℕ) (z : Sample × Batch) : Sample :=
  (z.1.1,Function.update z.1.2 k z.2)

private theorem resample_map (h : G.bounded B) (k : ℕ) :
    MeasurePreserving (resample k) (G.sample.prod (G.batches k)) G.sample := by
  have := clocks_prob h
  have := batches_prob h
  let L := Measure.infinitePi G.clocks
  let N := Measure.infinitePi G.batches
  exact ((MeasurePreserving.id L).prod (update_family G.batches k)).comp
    (measurePreserving_prodAssoc L N (G.batches k))

private def background (G : Game) (k : ℕ) (w : Sample) :=
  (fun i => ((w.1 i).1,i+1,(w.1 i).2)) '' G.active ∪
    point '' (⋃ l, ⋃ (_ : l ≠ k), cloud (w.2 l))

private theorem events_resample (G : Game) (k : ℕ) (w : Sample) (b : Batch) :
    G.events (resample k (w,b)) = background G k w ∪ point '' cloud b := by
  have he : stream (resample k (w,b)) = (⋃ l, ⋃ (_ : l ≠ k), cloud (w.2 l)) ∪ cloud b := by
    ext p
    simp only [stream,resample,mem_iUnion,mem_union]
    constructor
    · rintro ⟨l,hl⟩
      by_cases hlk : l = k
      · subst l; exact Or.inr (by simpa using hl)
      · exact Or.inl ⟨l,hlk,by simpa [hlk] using hl⟩
    · rintro (⟨l,hlk,hl⟩ | hb)
      · exact ⟨l,by simpa [hlk] using hl⟩
      · exact ⟨k,by simpa using hb⟩
  rw [events,he,image_union,← union_assoc]
  rfl

private theorem mecke_part (h : G.bounded B)
    (hf : Measurable (fun z : Sample × Event => F (G.events z.1) z.2))
    (hi : Measurable (fun z : Sample × Event => F (insert z.2 (G.events z.1)) z.2))
    (k : ℕ) :
    (∫⁻ w, part G F k w ∂G.sample) =
      ∫⁻ p, ∫⁻ w, F (insert (point p) (G.events w)) (point p) ∂G.sample
        ∂uniform.prod (G.ν.restrict (band k)) := by
  have := sample_prob h
  have := band_finite h k
  have := batches_prob h k
  have mp := resample_map h k
  let f (w : Sample) (p : Cloud.Point) := F (insert (point p) (G.events w)) (point p)
  have hm : Measurable (Function.uncurry f) :=
    hi.comp (measurable_fst.prodMk (point_meas.comp measurable_snd))
  have he (p : Cloud.Point) : (∫⁻ w, f w p ∂G.sample) =
      ∫⁻ z, f (resample k z) p ∂G.sample.prod (G.batches k) :=
    (mp.lintegral_comp (hm.comp (measurable_id.prodMk measurable_const))).symm
  change _ = ∫⁻ p, ∫⁻ w, f w p ∂G.sample ∂uniform.prod (G.ν.restrict (band k))
  simp_rw [he]
  rw [← mp.lintegral_comp (part_meas hf k)]
  refine IID.Ranked.with_background G.sample (G.batches k) (uniform.prod (G.ν.restrict (band k)))
    (part G F k ∘ resample k) (fun z => f (resample k z)) ((part_meas hf k).comp mp.measurable)
    (hm.comp ((mp.measurable.comp measurable_fst).prodMk measurable_snd)) ?_
  intro w
  let H (C : Set Cloud.Point) (p : Cloud.Point) := F (background G k w ∪ point '' C) (point p)
  have ha (b : Batch) (p : Cloud.Point) :
      H (cloud b) p = F (G.events (resample k (w,b))) (point p) := by
    rw [events_resample]
  have hb (b : Batch) (p : Cloud.Point) : H (insert p (cloud b)) p = f (resample k (w,b)) p := by
    simp only [H,f,events_resample,image_insert_eq,union_insert]
  have hw : Measurable (fun z : Batch × Cloud.Point => resample k (w,z.1)) :=
    mp.measurable.comp (measurable_const.prodMk measurable_fst)
  have h₁ : Measurable (fun z : Batch × Cloud.Point => H (cloud z.1) z.2) := by
    simp_rw [ha]
    exact hf.comp (hw.prodMk (point_meas.comp measurable_snd))
  have h₂ : Measurable (fun z : Batch × Cloud.Point => H (insert z.2 (cloud z.1)) z.2) := by
    simp_rw [hb]
    exact hm.comp (hw.prodMk measurable_snd)
  have hh := Cloud.mecke (G.ν.restrict (band k)) H h₁ h₂
  simp_rw [hb,ha] at hh
  simpa only [Function.comp_apply,part,resample,Function.update_self] using hh

theorem mecke (h : G.bounded B)
    (hf : Measurable (fun z : Sample × Event => F (G.events z.1) z.2))
    (hi : Measurable (fun z : Sample × Event => F (insert z.2 (G.events z.1)) z.2)) :
    (∫⁻ w, streamSum w (F (G.events w)) ∂G.sample) =
      ∫⁻ p, ∫⁻ w, F (insert (point p) (G.events w)) (point p) ∂G.sample ∂uniform.prod G.ν := by
  have := band_finite h
  have hm : uniform.prod G.ν = Measure.sum (fun k => uniform.prod (G.ν.restrict (band k))) := by
    rw [← Measure.prod_sum_right,← Measure.restrict_iUnion band_disjoint band_measurable,
      band_cover,Measure.restrict_eq_self_of_ae_mem (h.2.2.2.1.mono fun _ hx => hx.1)]
  change (∫⁻ w, ∑' k, part G F k w ∂G.sample) = _
  rw [hm,lintegral_sum_measure,lintegral_tsum (fun k => (part_meas hf k).aemeasurable)]
  exact tsum_congr (mecke_part h hf hi)

end Sharp.PS.Cal
