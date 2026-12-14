module

public import ProphetSecretary.Proofs.Games.MassData
public import ProphetSecretary.Proofs.Games.PercentileCalBounds

/-! The acceptance event in a virtual trial strictly after the distinguished
clock. The extension of W outside the clock interval is only for measurability. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game

variable {E : Normal}

def event (E : Normal) (j : ℕ) := {z : Sample × ℝ |
  E.G.H j z.2 z.1 ∧ E.G.W j (max 0 (min 1 z.2)) z.1 < E.a ∧ (z.1.1 0).1 < z.2}

theorem after_meas (h : E.valid) (j : ℕ) : MeasurableSet (event E j) :=
  (measurableSet_setOfPred.mpr (measurable_H h.2.2.2.1 h.1.1.2.1 j)).inter
    ((measurableSet_lt (measurable_W h.2.2.2.1 h.1.1.2.1 j) measurable_const).inter
      (measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst.fst).fst measurable_snd))

theorem after_int (h : E.valid) (j : ℕ) :
    Integrable (fun z => ind (z ∈ event E j)) (E.G.sample.prod uniform) := by
  have := sample_prob h.2.2.2.1
  exact (integrable_const _).indicator (after_meas h j)

theorem after_prod (h : E.valid) (j : ℕ) :
    after E j = ∫ z, ind (z ∈ event E j) ∂E.G.sample.prod uniform := by
  have := sample_prob h.2.2.2.1
  rw [integral_prod _ (after_int h j),after]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [event,mem_ofPred_eq,W_clamp _ _ _ (Ioc_subset_Icc_self ht)]

theorem after_integral (h : E.valid) (j : ℕ) :
    after E j = ∫ t, ∫ w,
      ind (E.G.H j t w ∧ E.G.W j (max 0 (min 1 t)) w < E.a ∧ (w.1 0).1 < t)
      ∂E.G.sample ∂uniform := by
  have := sample_prob h.2.2.2.1
  exact (after_prod h j).trans (integral_prod_symm _ (after_int h j))

theorem after_eq (h : E.valid) (j : ℕ) :
    after E j = prob (E.G.sample.prod uniform)
      (fun z => E.G.H j z.2 z.1 ∧ E.G.W j z.2 z.1 < E.a ∧ (z.1.1 0).1 < z.2) := by
  have := sample_prob h.2.2.2.1
  rw [after_prod h j]
  trans (E.G.sample.prod uniform).real (event E j)
  · exact integral_indicator_one (after_meas h j)
  refine measureReal_congr ?_
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ht] with z hz
  simp only [event,mem_ofPred_eq,W_clamp _ _ _ (Ioc_subset_Icc_self hz)]

theorem after_bounds (h : E.valid) (j : ℕ) : after E j ∈ Icc 0 (E.G.R j E.a) := by
  have := sample_prob h.2.2.2.1
  have hb := h.2.2.2.1
  have hz := h.1.1.2.1
  refine ⟨by rw [after_eq h j]; exact measureReal_nonneg,?_⟩
  have hi := Percentile.accepts_int hb hz j E.a
  rw [after_prod h j,Percentile.R_integral hb hz,← integral_prod_symm _ hi]
  refine integral_mono (after_int h j) hi ?_
  intro z
  by_cases hw : z ∈ event E j
  · have hh : E.G.H j z.2 z.1 ∧ E.G.W j (max 0 (min 1 z.2)) z.1 < E.a := ⟨hw.1,hw.2.1⟩
    simp [ind,Percentile.accepts,hw,hh]
  · simp [ind,Percentile.accepts,hw]
    split <;> simp

end Sharp.PS.Mass
