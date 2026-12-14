module

public import ProphetSecretary.Proofs.Prices.Density
public import ProphetSecretary.Proofs.Prices.AreaData
public import ProphetSecretary.Proofs.Prices.MovementDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bound on the density independent of the chosen measurable time.
A constant lower bound on denLoss suffices for integrability, so this
argument needs none of the numerical restrictions on the parameters. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Density

theorem rate_nonneg {E : Normal} (h : E.valid) : 0 ≤ (data E).l :=
  neg_nonneg.mpr (log_nonpos (Area.q_range h).1.le (Area.q_range h).2.le)

theorem phi_mem (u : Data) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : u.φ x s ∈ Icc 0 1 := by
  unfold Data.φ ind
  split
  · split <;> simp
  · have := Movement.T₀_pos u.l
    have hr : 0 ≤ pos (x-u.a)/(T₀ u.l*s) := by unfold pos; positivity
    have hb : pos (1 - pos (x-u.a)/(T₀ u.l*s)) ≤ 1 :=
      max_le (sub_le_self _ hr) zero_le_one
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (le_max_right _ _) hb 2).trans (by norm_num)⟩

private theorem density_bound (u : Data) (hl : 0 ≤ u.l) :
    ∃ C : ℝ, ∀ (s : ℝ → ℝ) x, 0 ≤ s x → u.density s x ∈ Icc 0 C := by
  let N := u.K-u.l*u.a
  let H := exp (-u.l/2)*(1+u.l^2/32)
  let L := min (N + min (u.l*N/2) 0) (N/H)
  have hh : 0 < H := by unfold H; positivity
  refine ⟨u.q * pos (1-L) * (1+1/2), fun s x hx => ?_⟩
  have hd : L ≤ u.denLoss x (s x) := by
    unfold Data.denLoss
    split
    · refine (min_le_left _ _).trans (add_le_add (le_add_of_nonneg_left ?_) (min_le_min le_rfl ?_))
      · exact mul_nonneg hl (le_max_right _ _)
      · exact mul_nonneg (by positivity) (le_max_right _ _)
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hl (le_max_right _ _))) hh.le)
  have hf := phi_mem u hx x
  have he := sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hl) hx))
  have hp := mul_nonneg u.q_pos.le (show 0 ≤ pos (1-u.denLoss x (s x)) from le_max_right _ _)
  have hq := mul_nonneg hf.1 he
  refine ⟨mul_nonneg hp (by positivity),?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hd _) le_rfl) u.q_pos.le)
    (add_le_add le_rfl (div_le_div_of_nonneg_right ((mul_le_of_le_one_left he hf.2).trans
      (sub_le_self _ (exp_pos _).le)) zero_le_two)) (by positivity)
    (mul_nonneg u.q_pos.le (le_max_right _ _))

theorem density_integrable {E : Normal} (h : E.valid) {s : ℝ → ℝ}
    (hs : (data E).lowerTime s) :
    IntervalIntegrable ((data E).density s) volume E.d (top E) := by
  obtain ⟨C,hC⟩ := density_bound (data E) (rate_nonneg h)
  by_cases hb : E.d ≤ top E
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb,integrableOn_Ioc_iff_integrableOn_Ioo]
    refine Integrable.of_bound ((data E).measurable_density hs.1).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have he := hC s x (hs.2 x hx).1
    rw [Real.norm_eq_abs,abs_of_nonneg he.1]
    exact he.2
  exact (hb (Measure.support_subset_of_isClosed (μ := E.D) (t := Iic (top E))
    isClosed_Iic (Area.D_le_top h) (PS.Cal.support_iff.mp (Area.d_support h)))).elim

end Sharp.Prices.Density
