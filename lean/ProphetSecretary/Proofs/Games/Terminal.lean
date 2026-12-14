module

public import ProphetSecretary.Proofs.Games.Duration
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-! Terminal error in ps/at.tex, Lemma lem:slope. Reflecting the offer
times about the midpoint turns a late offer into an early one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Cut
open Game

variable {G : Game} {B t x : ℝ} {r : Policy}

def before (t : ℝ) (G : Game) (e : Event) :=
  if e.1 ≤ t then G.score e else G.J

theorem measurable_before (t : ℝ) (G : Game) : Measurable (before t G) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) G.measurable_score
    measurable_const

theorem integrable_before (h : G.bounded B) (hr : G.Legal r) (t : ℝ) :
    Integrable (fun z => before t G (G.play r z)) (uniform.prod G.sample) := by
  have := sample_prob h
  have hm : MeasurableSet {z | (G.play r z).1 ≤ t} := measurableSet_le hr.1.fst measurable_const
  exact Integrable.piecewise hm.nullMeasurableSet (integrable_score h hr).integrableOn
    (integrable_const G.J).integrableOn

private def flipClock (p : ℝ × ℝ) := (1-p.1,p.2)
private def flipBatch (b : Batch) : Batch := (b.1,fun j => flipClock (b.2 j))
private def flipTimes (w : Sample) : Sample :=
  (fun i => flipClock (w.1 i),fun k => flipBatch (w.2 k))

private theorem flip_uniform : MeasurePreserving (fun u : ℝ => 1-u) uniform uniform := by
  have he : (fun u : ℝ => 1-u) ⁻¹' Icc (0:ℝ) 1 = Icc 0 1 := by
    ext u
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  rw [uniform, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hm := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
    (measurableSet_Icc (a := 0) (b := 1))
  rw [he] at hm
  exact hm

private theorem flip_map (h : G.bounded B) :
    MeasurePreserving flipTimes G.sample G.sample := by
  have := clocks_prob h
  have := batches_prob h
  have hlabel (i : ℕ) : MeasurePreserving flipClock (G.clocks i) (G.clocks i) := by
    let μ := if i ∈ G.active then G.law i else Measure.dirac 0
    have : IsProbabilityMeasure μ := by
      unfold μ
      split_ifs with hi
      · exact (h.2.2.1 i hi).1.1
      · infer_instance
    exact flip_uniform.prod (MeasurePreserving.id μ)
  have hbatch (k : ℕ) : MeasurePreserving flipBatch (G.batches k) (G.batches k) := by
    have := band_finite h k
    let ν := G.ν.restrict (band k)
    have hm : MeasurePreserving flipClock (uniform.prod (normalize ν))
        (uniform.prod (normalize ν)) := flip_uniform.prod (MeasurePreserving.id _)
    exact (MeasurePreserving.id _).prod (mapFamily (μ := fun _ => uniform.prod (normalize ν))
      (ρ := fun _ => uniform.prod (normalize ν)) (fun _ => hm))
  exact (mapFamily hlabel).prod (mapFamily hbatch)

private theorem flip_mem {e : Event} {w : Sample} (he : e ∈ G.events w) :
    (1-e.1,e.2) ∈ G.events (flipTimes w) := by
  obtain ⟨i,hi,rfl⟩ := mem_events.mp he
  apply mem_events.mpr
  rcases i with i|⟨k,j⟩
  · exact ⟨.inl i,hi,rfl⟩
  · exact ⟨.inr (k,j),hi,rfl⟩

private def reversed (z : ℝ × Sample) : ℝ × Sample := (z.1,flipTimes z.2)

private theorem before_pointwise (h : G.bounded B) (hb : G.bonus = 0)
    (r : Policy) (ht : t ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    ∀ᵐ z ∂uniform.prod G.sample, |G.score (G.play r z) - before t G (G.play r z)| ≤
      B * Duration.hit G x (1-t) (reversed z) + (x + G.J*(1-t)) := by
  have := sample_prob h
  have mp := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
  have hpos := amounts_ae h (p := fun y => 0 ≤ y) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
    (h.2.2.2.1.mono fun _ hy => hy.1)
  filter_upwards [mp.ae (amounts_bounded h),mp.ae hpos] with z hu hl
  have hj := mul_nonneg h.2.1 (sub_nonneg.mpr ht.2.le)
  have hp := mul_nonneg h.1 (Duration.hit_nonneg G x (1-t) (reversed z))
  have hn := add_nonneg hp (add_nonneg hx.le hj)
  unfold before
  split_ifs with he
  · rw [sub_self,abs_zero]
    exact hn
  rcases G.play_mem_or_expiry r z with ha|ha
  · have hlo : t ≤ elapsed (G.play r z) := le_min ht.2.le (lt_of_not_ge he).le
    have hhi : elapsed (G.play r z) ≤ 1 := min_le_left _ _
    have hamt : amount (G.play r z) ≤ B * Duration.hit G x (1-t) (reversed z) + x := by
      rcases le_or_gt (amount (G.play r z)) x with hm|hm
      · exact hm.trans (le_add_of_nonneg_left hp)
      have hh : Duration.hit G x (1-t) (reversed z) = 1 :=
        ite_eq_left ⟨_,flip_mem ha,sub_le_sub_left (lt_of_not_ge he).le _,hm⟩
      rw [hh,mul_one]
      exact (hu _ ha).trans (le_add_of_nonneg_right hx.le)
    rw [score,hb,zero_mul,add_zero,abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hlo h.2.1,hp,hx,hl _ ha]
    · linarith only [hamt,hj,mul_le_mul_of_nonneg_left hhi h.2.1]
  · rw [ha,score_expiry,hb,add_zero,sub_self,abs_zero]
    exact hn

theorem before_error (h : G.bounded B) (hb : G.bonus = 0) (hr : G.Legal r)
    (ht : t ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    |G.value r - ∫ z, before t G (G.play r z) ∂uniform.prod G.sample| ≤
      B*(1-t)*G.count x + x + G.J*(1-t) := by
  have := sample_prob h
  have mp : MeasurePreserving reversed (uniform.prod G.sample) (uniform.prod G.sample) :=
    (MeasurePreserving.id uniform).prod (flip_map h)
  let f := Duration.hit G x (1-t)
  have hm : Measurable f :=
    (measurable_const.indicator (G.measurable_early x (1-t))).comp measurable_snd
  have hi := (mp.integrable_comp_of_integrable (Duration.integrable_hit h x (1-t))).const_mul B
  rw [value, ← integral_sub (integrable_score h hr) (integrable_before h hr t)]
  refine abs_integral_le_integral_abs.trans ?_
  have hle : (∫ z, |G.score (G.play r z) - before t G (G.play r z)| ∂uniform.prod G.sample) ≤
      ∫ z, B * f (reversed z) + (x + G.J*(1-t)) ∂uniform.prod G.sample :=
    integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (hi.add (integrable_const _)) (before_pointwise h hb r ht hx)
  refine hle.trans ?_
  have hi' : Integrable (fun z => B * f (reversed z)) (uniform.prod G.sample) := hi
  rw [integral_add hi' (integrable_const _),integral_const_mul,integral_pull mp hm,
    integral_const,probReal_univ,one_smul,add_assoc (B*(1-t)*_), mul_assoc B]
  have hu : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Duration.hit_mean h hx.le (h.2.2.2.2.2 x hx) hu) h.1) le_rfl

end Sharp.PS.Cut
