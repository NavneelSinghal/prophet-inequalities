module

public import ProphetSecretary.Proofs.IID.BellmanMeckeInsert

/-! The stream term in the two-state Bellman equations (iid/preliminaries.tex).
Condition on the seed and on the clock of the deterministic offer. Integrating
the positive part of the excess until the stopping time gives an upper bound
for every policy, with equality at the threshold. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game Cloud

namespace Mecke

def available (C : ℝ → ℝ) (A : Batch → Event) (z : Batch × Point) :=
  if z.2.1 ≤ elapsed (A z.1) then pos (z.2.2 - C z.2.1) else 0

variable {I : Ranked} {s t u : ℝ} {q : Bool} {r : Policy} {C : ℝ → ℝ} {A : Batch → Event}

theorem measurable_available (hm : Measurable A) (hc : Measurable C) :
    Measurable (available C A) :=
  Measurable.ite (measurableSet_le measurable_snd.fst
    (measurable_const.min (hm.comp measurable_fst).fst))
    ((measurable_snd.snd.sub (hc.comp measurable_snd.fst)).max measurable_const)
    measurable_const

theorem integrable_available (I : Ranked) (s : ℝ) (hm : Measurable A)
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z) :
    Integrable (available C A) ((batchLaw (I.μ s)).prod (uniform.prod (I.μ s))) := by
  have ht : ∀ᵐ z ∂uniform, z ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  apply (((I.int_μ s).abs.comp_snd uniform).comp_snd (batchLaw (I.μ s))).mono'
    (measurable_available hm hc).aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=batchLaw (I.μ s))).ae
    ((Measure.quasiMeasurePreserving_fst (ν:=I.μ s)).ae ht)] with z hz
  rw [Real.norm_eq_abs]
  unfold available pos
  split
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (hn _ hz)).trans (le_abs_self _)) (abs_nonneg _)
  · rw [abs_zero]; exact abs_nonneg _

theorem available_integral (I : Ranked) (s : ℝ) (hm : Measurable A)
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z)
    (ha : ∀ᵐ b ∂batchLaw (I.μ s), elapsed (A b) ∈ Icc (0:ℝ) 1) :
    (∫ z, available C A z ∂(batchLaw (I.μ s)).prod (uniform.prod (I.μ s))) =
      ∫ b, ∫ z in (0:ℝ)..elapsed (A b), (∫ y, pos (y-C z) ∂I.μ s) ∂volume ∂batchLaw (I.μ s) := by
  have hint := integrable_available I s hm hc hn
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [ha, hint.prod_right_ae] with b hb hi
  rw [integral_prod _ hi, intervalIntegral.integral_of_le hb.1]
  let g (t : ℝ) := ∫ y, pos (y-C t) ∂I.μ s
  change _ = ∫ z in Ioc 0 (elapsed (A b)), g z
  have he : uniform.restrict (Iic (elapsed (A b))) =
      volume.restrict (Ioc 0 (elapsed (A b))) := by
    rw [uniform, Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext z
    simp [and_comm,and_assoc]
    grind
  rw [← he, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ≤ elapsed (A b)
  · rw [indicator_of_mem (show z ∈ Iic (elapsed (A b)) from hz)]
    simp [available,hz,g]
  · rw [indicator_of_notMem (show z ∉ Iic (elapsed (A b)) from hz)]
    simp [available,hz]

def thresholdAt (I : Ranked) (q : Bool) (t : ℝ) (r : Policy) (u : ℝ) (C : ℝ → ℝ) :=
  ∀ (b : Batch) (z y : ℝ), z ∈ Ioo (0:ℝ) 1 → z ≠ t →
    (r u {a ∈ I.scene q t b | a.1 < z} (z,0,y) ↔ C z ≤ y)

theorem fresh (I : Ranked) (q : Bool) (t s : ℝ) (b : Batch) :
    ∀ᵐ p ∂uniform.prod (I.μ s), p.1 ∈ Ioo (0:ℝ) 1 ∧ p.1 ≠ t ∧
        ∀ e ∈ I.scene q t b, e.1 ≠ p.1 := by
  refine Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ z ∂uniform, z ∈ Ioo (0:ℝ) 1 ∧ z ≠ t ∧ ∀ e ∈ I.scene q t b, e.1 ≠ z from ?_)
  have ht : ∀ᵐ z ∂uniform, z ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have he (x : ℝ) : ∀ᵐ z ∂uniform, z ≠ x := by rw [ae_iff]; simp [uniform]
  filter_upwards [ht, he t, ae_all_iff.mpr (fun i => he (b.2 i).1)] with z hz hn hi
  refine ⟨hz,hn,?_⟩
  intro e h
  rcases scene_mem h with rfl | ⟨i,_,rfl⟩
  · exact hn.symm
  · exact (hi i).symm

theorem compare_point {b : Batch} {p : Point}
    (hi : InjOn Prod.fst (I.scene q t b))
    (hf : p.1 ∈ Ioo (0:ℝ) 1 ∧ p.1 ≠ t ∧ ∀ e ∈ I.scene q t b, e.1 ≠ p.1) :
    selectedGain I q t r u C b p ≤ available C (fun b => stop r u (I.scene q t b)) (b,p) ∧
    (thresholdAt I q t r u C →
      selectedGain I q t r u C b p = available C (fun b => stop r u (I.scene q t b)) (b,p)) := by
  have he := inserted_iff (r:=r) (u:=u) (e:=ordinary p) (scene_finite I q t b) hi hf.1.2.le hf.2.2
  have hn : ordinary p ≠ expiry := by
    intro h
    have hh : p.1 = 2 := congrArg Prod.fst h
    exact hf.1.2.not_ge (hh.symm ▸ (by norm_num : (1:ℝ) ≤ 2))
  unfold selectedGain credit available
  split
  next h =>
    have hz : p.1 ≤ elapsed (stop r u (I.scene q t b)) := (he.mp h).1
    rw [h,ite_eq_left hz,gain,ite_eq_left (show source (ordinary p) = 0 ∧ ordinary p ≠ expiry
      from ⟨rfl,hn⟩)]
    exact ⟨le_rfl,fun _ => rfl⟩
  next h =>
    split
    next hz =>
      refine ⟨le_max_right _ _,fun hr => ?_⟩
      have hy : ¬C p.1 ≤ p.2 := fun hy =>
        h (he.mpr ⟨hz,(hr b p.1 p.2 hf.1 hf.2.1).mpr hy⟩)
      exact (max_eq_right (sub_nonpos.mpr (le_of_not_ge hy))).symm
    next => exact ⟨le_rfl,fun _ => rfl⟩

end Mecke

open Mecke

variable {I : Ranked} {s t u : ℝ} {q : Bool} {r : Policy} {C : ℝ → ℝ}

theorem stream_bound (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : Measurable (fun b => stop r u (I.scene q t b)))
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z) :
    (∫ b, gain C (stop r u (I.scene q t b)) ∂batchLaw (I.μ s)) ≤
      ∫ b, ∫ z in (0:ℝ)..elapsed (stop r u (I.scene q t b)),
        (∫ y, pos (y-C z) ∂I.μ s) ∂volume ∂batchLaw (I.μ s) := by
  have hs := integrable_selected s hm hc hn
  rw [inserted_gain s hm hc hn, ← available_integral I s hm hc hn (scene_elapsed ht)]
  refine le_trans (le_of_eq (integral_prod _ hs).symm) (integral_mono_ae hs
    (integrable_available I s hm hc hn) ?_)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (selected_meas hm hc)
    (measurable_available hm hc))).mpr
  filter_upwards [scene_distinct I q t s] with b hb
  filter_upwards [fresh I q t s b] with p hp
  exact (compare_point hb hp).1

theorem stream_equal (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : Measurable (fun b => stop r u (I.scene q t b)))
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z)
    (hr : ∀ (b : Batch) (z y : ℝ), z ∈ Ioo (0:ℝ) 1 → z ≠ t →
      (r u {a ∈ I.scene q t b | a.1 < z} (z,0,y) ↔ C z ≤ y)) :
    (∫ b, gain C (stop r u (I.scene q t b)) ∂batchLaw (I.μ s)) =
      ∫ b, ∫ z in (0:ℝ)..elapsed (stop r u (I.scene q t b)),
        (∫ y, pos (y-C z) ∂I.μ s) ∂volume ∂batchLaw (I.μ s) := by
  have hs := integrable_selected s hm hc hn
  rw [inserted_gain s hm hc hn, ← available_integral I s hm hc hn (scene_elapsed ht)]
  refine (integral_prod _ hs).symm.trans (integral_congr_ae ?_)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (selected_meas hm hc)
    (measurable_available hm hc))).mpr
  filter_upwards [scene_distinct I q t s] with b hb
  filter_upwards [fresh I q t s b] with p hp
  exact (compare_point hb hp).2 hr

end Sharp.IID.Ranked
