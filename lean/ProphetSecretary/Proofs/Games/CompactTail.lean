module

public import ProphetSecretary.Model
import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Realizing a decreasing tail by an inverse on positive ranks. A stream
uses all ranks that yield positive marks. A label retains the ranks of
the unit interval that yield zero, so its total mass is one. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.PS.Compact

def rightTail (f : ℝ → ℝ) (x : ℝ) := sSup (f '' Ioi x)

variable {f : ℝ → ℝ} {B x : ℝ}

private theorem tail_bdd (ha : AntitoneOn f (Ioi 0)) (hx : 0 < x) :
    BddAbove (f '' Ioi x) := by
  refine ⟨f x,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ha hx (hx.trans hy) (le_of_lt hy)

theorem tail_le (ha : AntitoneOn f (Ioi 0)) (hx : 0 < x) : rightTail f x ≤ f x := by
  refine csSup_le ((nonempty_Ioi).image f) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact ha hx (hx.trans hy) (le_of_lt hy)

theorem tail_nonneg (ha : AntitoneOn f (Ioi 0)) (hn : ∀ x > 0, 0 ≤ f x) (hx : 0 < x) :
    0 ≤ rightTail f x := by
  obtain ⟨y,hy⟩ := nonempty_Ioi (a := x)
  exact (hn y (hx.trans hy)).trans (le_csSup (tail_bdd ha hx) ⟨y,hy,rfl⟩)

theorem tail_ae (ha : AntitoneOn f (Ioi 0)) (_hn : ∀ x > 0, 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), rightTail f x = f x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ha.countable_not_continuousWithinAt.ae_notMem (volume.restrict (Ioi 0))] with x hx hc
  refine le_antisymm (tail_le ha hx) ?_
  have ht : ContinuousWithinAt f (Ioi 0) x := by_contra fun hh => hc ⟨hx,hh⟩
  have hh : Tendsto f (𝓝[>] x) (𝓝 (f x)) := ht.mono (Ioi_subset_Ioi (le_of_lt hx))
  refine le_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact le_csSup (tail_bdd ha hx) ⟨y,hy,rfl⟩

private def levels (f : ℝ → ℝ) (B u : ℝ) := insert 0 {x ∈ Ioc (0:ℝ) B | u < f x}
private def draw (f : ℝ → ℝ) (B u : ℝ) := sSup (levels f B u)

private theorem levels_bdd (hb : 0 < B) (u : ℝ) : BddAbove (levels f B u) := by
  refine ⟨B,?_⟩
  rintro _ (rfl|⟨hx,_⟩)
  · exact hb.le
  · exact hx.2

private theorem draw_mem (hb : 0 < B) (u : ℝ) : draw f B u ∈ Icc 0 B := by
  refine ⟨le_csSup (levels_bdd hb u) (mem_insert _ _),csSup_le (insert_nonempty _ _) ?_⟩
  rintro _ (rfl|⟨hx,_⟩)
  · exact hb.le
  · exact hx.2

private theorem draw_meas (f : ℝ → ℝ) (hb : 0 < B) : Measurable (draw f B) := by
  suffices Antitone (draw f B) from this.measurable
  intro u v huv
  refine csSup_le (insert_nonempty _ _) fun y hy => le_csSup (levels_bdd hb u) ?_
  rcases hy with rfl|⟨hy,hf⟩
  · exact mem_insert _ _
  · exact .inr ⟨hy,huv.trans_lt hf⟩

private theorem draw_lt (hb : 0 < B) (ha : AntitoneOn f (Ioi 0))
    (hz : ∀ x > B, f x = 0) (hx : 0 < x) {u : ℝ} (hu : 0 < u) :
    x < draw f B u ↔ u < rightTail f x := by
  constructor
  · intro h
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h
    rcases hy with rfl|⟨_,hy⟩
    · exact (hx.not_gt hxy).elim
    · exact hy.trans_le (le_csSup (tail_bdd ha hx) ⟨y,hxy,rfl⟩)
  · intro h
    obtain ⟨_,⟨y,hxy,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (nonempty_Ioi.image f) h
    have hB : y ≤ B := le_of_not_gt fun hgt => hu.not_ge ((hz y hgt) ▸ hy.le)
    exact (show x < y from hxy).trans_le
      (le_csSup (levels_bdd hb u) (.inr ⟨⟨hx.trans hxy,hB⟩,hy⟩))

/-- The upper tail at each positive threshold has finite mass even
when the total intensity of positive marks is infinite. -/
theorem stream_law (hb : 0 < B) (ha : AntitoneOn f (Ioi 0)) (hn : ∀ x > 0, 0 ≤ f x)
    (hz : ∀ x > B, f x = 0) :
    ∃ ν : Law, (∀ᵐ x ∂ν, x ∈ Ioc 0 B) ∧
      ∀ x > 0, ν (Ioi x) < ⊤ ∧ ν.real (Ioi x) = rightTail f x := by
  let R := {u : ℝ | 0 < u ∧ 0 < draw f B u}
  have hm := draw_meas f hb
  have hR : MeasurableSet R := measurableSet_Ioi.inter (hm measurableSet_Ioi)
  let ν := (volume.restrict R).map (draw f B)
  refine ⟨ν,(ae_map_iff hm.aemeasurable measurableSet_Ioc).mpr ?_,?_⟩
  · filter_upwards [ae_restrict_mem hR] with u hu
    exact ⟨hu.2,(draw_mem hb u).2⟩
  · intro x hx
    have he : (draw f B ⁻¹' Ioi x) ∩ R = Ioo 0 (rightTail f x) := by
      ext u
      constructor
      · rintro ⟨hu,hp,_⟩
        exact ⟨hp,(draw_lt hb ha hz hx hp).mp hu⟩
      · rintro ⟨hp,hu⟩
        have hh := (draw_lt hb ha hz hx hp).mpr hu
        exact ⟨hh,hp,hx.trans hh⟩
    have hν : ν (Ioi x) = ENNReal.ofReal (rightTail f x) := by
      unfold ν
      rw [Measure.map_apply hm measurableSet_Ioi,
        Measure.restrict_apply (hm measurableSet_Ioi),he,Real.volume_Ioo,sub_zero]
    rw [measureReal_def,hν,ENNReal.toReal_ofReal (tail_nonneg ha hn hx)]
    exact ⟨ENNReal.ofReal_lt_top,rfl⟩

/-- Uniform ranks produce a bounded label with the same positive tail. -/
theorem label_law (hb : 0 < B) (ha : AntitoneOn f (Ioi 0)) (hn : ∀ x > 0, 0 ≤ f x)
    (hz : ∀ x > B, f x = 0) (hu : ∀ x > 0, f x ≤ 1) :
    ∃ μ : Law, Offer μ ∧ (∀ᵐ x ∂μ, x ≤ B) ∧ ∀ x > 0, μ.real (Ioi x) = rightTail f x := by
  have hm := draw_meas f hb
  have : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩
  have : IsProbabilityMeasure (uniform.map (draw f B)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : ∀ᵐ x ∂uniform.map (draw f B), x ∈ Icc 0 B :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr (.of_forall (draw_mem hb))
  refine ⟨uniform.map (draw f B),⟨inferInstance,he.mono fun _ hx => hx.1,?_⟩,
    he.mono fun _ hx => hx.2,?_⟩
  · refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
    filter_upwards [he] with x hx
    simpa only [id_eq,Real.norm_of_nonneg hx.1] using hx.2
  · intro x hx
    have hpre : (draw f B ⁻¹' Ioi x) ∩ Ioc 0 1 = Ioo 0 (rightTail f x) := by
      ext u
      exact ⟨fun h => ⟨h.2.1,(draw_lt hb ha hz hx h.2.1).mp h.1⟩,
        fun h => ⟨(draw_lt hb ha hz hx h.1).mpr h.2,h.1,
          h.2.le.trans ((tail_le ha hx).trans (hu _ hx))⟩⟩
    rw [measureReal_def,Measure.map_apply hm measurableSet_Ioi,uniform,
      Measure.restrict_apply (hm measurableSet_Ioi),hpre,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal (tail_nonneg ha hn hx)]

end Sharp.PS.Compact
