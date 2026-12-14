module

public import ProphetSecretary.Proofs.Games.CalPrior
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Small
open Game

/-- Cauchy's mean value theorem applied to A and the square function
expresses the normalized gain as half of R(x)/x for an interior x. -/
theorem from_R {F : Game} (h : F.Enlarged) (hJ : 0 < F.J) (j : ℕ) {y r ε : ℝ}
    (hy : 0 < y) (he : 0 < ε) (hr : ∀ x ∈ Ioc (0:ℝ) y, |F.R j x / x - r| < ε) :
    |F.A j y / y^2 - r/2| < ε := by
  obtain ⟨B,hb⟩ := h.1
  have hd := Cal.A_deriv hb h.2.1 hJ j
  have hc : Continuous (F.A j) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,hxy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (F.A j) (F.R j) hy
    hc.continuousOn (fun x _ => hd x) (fun x => x^2) (fun x => 2*x)
    (by fun_prop) (fun x _ => by simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,(Cal.A_zero hb h.2.1 j).1] at hxy
  have hx0 := hx.1
  have heq : F.A j y / y^2 - r/2 = (F.R j x / x - r)/2 := by
    field_simp
    linarith
  rw [heq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((hr x (Ioo_subset_Ioc_self hx)).trans (by linarith))

end Sharp.PS.Small
