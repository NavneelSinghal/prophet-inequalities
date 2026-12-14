module

public import ProphetSecretary.Proofs.Games.FloorStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

theorem accurate_eventually {G : Game} (h : G.CompactGame) (hc : G.calibrated)
    (hm : Small.Means G) (hc1 : c < 1) : ∀ᶠ b in 𝓝[>] (0:ℝ), Accurate G b := by
  have hk := h.1.2.1.trans_le (Small.J_le h.1)
  have he : 0 < (1-c)/(200000*G.K₀) := div_pos (sub_pos.mpr hc1) (by positivity)
  filter_upwards [Small.estimates h.1 hm (allowance_tends h.1 hm) _ he] with b hb F hf j hj x hx
  obtain ⟨hr,ha⟩ := hb F hf j hj x hx
  have hp := hx.1
  obtain ⟨hrl,hru⟩ := abs_lt.mp hr
  obtain ⟨hal,hau⟩ := abs_lt.mp ha
  field_simp at hrl hru hal hau
  have h1 := mul_le_mul_of_nonneg_right (alpha_lower h.1 hc j) hp.le
  have h2 := mul_le_mul_of_nonneg_right (alpha_lower h.1 hc j) (sq_nonneg x)
  have h3 := mul_pos (sub_pos.mpr hc1) hp
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hrl,h1,h3]
  · linarith only [hru,h1,h3]
  · linarith only [hal,h2]
  · linarith only [hau,h2]

end Sharp.PS.Floor
