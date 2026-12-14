module

public import ProphetSecretary.Prices
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.SlotsCount

/-! The background of the finite price approximation contains the retained
labels and one label with the law of the omitted maximum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

variable {E : Normal} {n : ℕ}

def tail (E : Normal) (n : ℕ) : Game :=
  {E.ordinary with active := E.ordinary.active ∩ Ioi n, ν := 0}

def base (E : Normal) (n : ℕ) : Game :=
  {E.ordinary with
    active := insert 0 (E.ordinary.active ∩ Iic n), ν := 0,
    law := Function.update E.ordinary.law 0 ((tail E n).sample.map (tail E n).M)}

theorem ordinary_bound (h : E.valid) : E.ordinary.bounded E.G.V :=
  bounded_without h.2.2.2.1 1

theorem ordinary_unit (h : E.valid) : E.ordinary.finiteUnit :=
  ⟨⟨⟨_,ordinary_bound h⟩,h.1.1.2⟩,h.2.1,
    (E.G.intensity_active_subset (show E.ordinary.active ⊆ E.G.active from fun _ hi => hi.1) _).trans_lt h.2.2.1⟩

theorem positive (h : E.valid) : positiveMarks E.ordinary.ν E.G.V := by
  obtain ⟨hf,hp⟩ := First.stream_pos (ordinary_unit h)
  exact ⟨hf,(hp.and (ordinary_bound h).2.2.2.1).mono fun _ hx => ⟨hx.1,hx.2.2⟩⟩

theorem no_zero (E : Normal) : 0 ∉ E.ordinary.active := fun h => h.2 rfl

theorem tail_bound (h : E.valid) (n : ℕ) : (tail E n).bounded E.G.V := by
  have hb := bounded_active_subset (ordinary_bound h)
    (show E.ordinary.active ∩ Ioi n ⊆ E.ordinary.active from inter_subset_left)
  refine ⟨hb.1,hb.2.1,hb.2.2.1,by simp [tail],by simp [tail],fun x hx => ?_⟩
  apply lt_of_le_of_lt _ (hb.2.2.2.2.2 x hx)
  simp only [intensity,tail,zero_add,add_apply]
  apply le_add_left
  simp

theorem tail_offer (h : E.valid) (n : ℕ) :
    Offer ((tail E n).sample.map (tail E n).M) ∧
    ∀ᵐ x ∂(tail E n).sample.map (tail E n).M, x ≤ E.G.V := by
  have hb := tail_bound h n
  have := sample_prob hb
  have hm := (tail E n).measurable_M.aemeasurable (μ:=(tail E n).sample)
  exact ⟨⟨(Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance,
    (ae_map_iff hm measurableSet_Ici).mpr (.of_forall ((tail E n).M_nonneg)),
    (integrable_map_measure measurable_id.aestronglyMeasurable hm).mpr (integrable_M hb)⟩,
    (ae_map_iff hm measurableSet_Iic).mpr (M_le hb)⟩

theorem base_finite (E : Normal) (n : ℕ) : (base E n).active.Finite :=
  ((finite_Iic n).inter_of_right _).insert 0

theorem base_bound (h : E.valid) (n : ℕ) : (base E n).bounded E.G.V := by
  have hb := ordinary_bound h
  have ho : ∀ i ∈ (base E n).active, Offer ((base E n).law i) ∧
      ∀ᵐ x ∂(base E n).law i, x ≤ E.G.V := by
    rintro i (rfl|hi)
    · simpa only [base,Function.update_self] using tail_offer h n
    · have hne : i ≠ 0 := by rintro rfl; exact no_zero E hi.1
      simpa only [base,Function.update_of_ne hne] using hb.2.2.1 i hi.1
  refine ⟨hb.1,hb.2.1,ho,by simp [base],by simp [base],fun x _ => ?_⟩
  rw [intensity,show (base E n).ν = 0 from rfl,zero_add,Measure.sum_apply _ measurableSet_Ioi,
    tsum_eq_sum (s:=(base_finite E n).toFinset) (fun i hi => by
      rw [ite_eq_right (by simpa using hi : i ∉ (base E n).active)]; simp)]
  refine ENNReal.sum_lt_top.mpr fun i hi => ?_
  have hi' : i ∈ (base E n).active := by simpa using hi
  have := (ho i hi').1.1
  rw [ite_eq_left hi']
  exact measure_lt_top _ _

theorem approx_bound (h : E.valid) (hn : 1 ≤ n) : (approx E n).bounded E.G.V :=
  bounded_slots (base_bound h n) (positive h) hn n

end Sharp.Prices.Approx
