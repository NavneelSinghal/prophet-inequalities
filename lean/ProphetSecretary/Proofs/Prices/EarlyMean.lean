module

public import ProphetSecretary.Proofs.Prices.EarlyData
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS Area
variable {E : Normal}

theorem db_eq (_h : E.valid) (hb : E.d < top E) :
    (data E).db = ∫ y, y ∂E.D := by
  simp only [data,Data.db,div_mul_cancel₀ _ (sub_pos.mpr hb).ne',add_sub_cancel]

theorem D_ge (h : E.valid) : ∀ᵐ x ∂E.D, E.d ≤ x := by
  filter_upwards [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] with x hx
  exact hx.elim (fun he => he.ge) (fun he => (d_lt h).le.trans he.1.le)

theorem db_le (h : E.valid) (hb : E.d < top E) : (data E).db ≤ top E := by
  have := D_prob h
  have hi : Integrable (fun y => y) E.D := ((bound h).2.2.1 0 (active h)).1.2.2
  rw [db_eq h hb]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hi (integrable_const _) (D_le_top h)

theorem db_ge (h : E.valid) (hb : E.d < top E) : E.d ≤ (data E).db := by
  have := D_prob h
  have hi : Integrable (fun y => y) E.D := ((bound h).2.2.1 0 (active h)).1.2.2
  rw [db_eq h hb]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae (integrable_const _) hi (D_ge h)

end Sharp.Prices.Early
