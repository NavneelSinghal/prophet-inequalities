module

public import ProphetSecretary.Proofs.Prices.EarlyMark
public import ProphetSecretary.Proofs.Prices.EarlyCostRate
import Mathlib.Tactic.Linarith

/-! Approximate the strict threshold from above. The ramp has width at most
the mean distinguished amount, so the approximation still vanishes at zero.
For each fixed mark the boundary is a single time, of uniform measure zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game Area

variable {E : Normal} {u : Data} {p q s y : ℝ}

private def ramp (u : Data) (n : ℕ) (s y : ℝ) :=
  min 1 (max 0 (1 - (u.db + s/2 - y) * ((n : ℝ) + 1/u.db)))

private def major (u : Data) (p q : ℝ) (n : ℕ) (s y : ℝ) :=
  ramp u n s y * (p + q*pos (u.b+s/2-y))

private def cap (u : Data) (p q : ℝ) := p + q * pos (u.b + 1)

private theorem full (hd : 0 < u.db) (n : ℕ) (hy : u.db + s/2 < y) :
    ramp u n s y = 1 := by
  refine min_eq_left (le_trans ?_ (le_max_right _ _))
  rw [le_sub_iff_add_le,add_le_iff_nonpos_right]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le)
    (add_nonneg (Nat.cast_nonneg _) (one_div_pos.mpr hd).le)

private theorem empty (n : ℕ) (hy : 0 < u.db + s/2 - y)
    (hn : 1 / (u.db + s/2 - y) ≤ (n : ℝ) + 1/u.db) :
    ramp u n s y = 0 := by
  have hh : 1 ≤ (u.db + s/2 - y) * ((n : ℝ) + 1/u.db) := by
    rw [mul_comm]
    exact (div_le_iff₀ hy).mp hn
  rw [ramp,max_eq_left (sub_nonpos.mpr hh),min_eq_right zero_le_one]

private theorem major_bounds (hp : 0 ≤ p) (hq : 0 ≤ q) (u : Data) (n : ℕ)
    (hs : s ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    major u p q n s y ∈ Icc 0 (cap u p q) := by
  have hn := add_nonneg hp (mul_nonneg hq (show 0 ≤ pos (u.b+s/2-y) from le_max_right _ _))
  exact ⟨mul_nonneg (le_min zero_le_one (le_max_left _ _)) hn,
    (mul_le_of_le_one_left hn (min_le_left _ _)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith [hs.2]) le_rfl) hq))⟩

private theorem major_smooth (hd : 0 < u.db) (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    Smooth (major u p q n) := by
  refine ⟨?_,fun _ hs _ hy => (major_bounds hp hq u n hs hy).1,
    ⟨_,fun _ hs _ hy => (major_bounds hp hq u n hs hy).2⟩,?_⟩
  · unfold Function.uncurry major ramp pos
    fun_prop
  · intro s hs
    have hu : u.db ≤ u.db + s/2 - 0 := by linarith [hs.1]
    have hn := (one_div_le_one_div_of_le hd hu).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
    rw [major,empty n (hd.trans_le hu) hn,zero_mul]

private theorem major_limit (hd : 0 < u.db) (p q : ℝ) (hy : y ≠ u.db + s/2) :
    Tendsto (fun n => major u p q n s y) atTop (𝓝 (weight u p q s y)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases hy.lt_or_gt with h|h
  · have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (1 / (u.db + s/2 - y)))
    filter_upwards [hn] with n hn
    rw [major,empty n (sub_pos.mpr h) (hn.trans (le_add_of_nonneg_right
      (one_div_pos.mpr hd).le)),zero_mul,weight,ite_eq_right h.not_gt]
  · filter_upwards with n
    rw [major,full hd n h,one_mul,weight,ite_eq_left h]

theorem smooth_cost (h : E.valid) (hb : E.d < top E) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ f : ℕ → ℝ → ℝ → ℝ, (∀ n, Smooth (f n)) ∧
      (∀ n, Covers (f n) (top E) (∫ y, y ∂E.D) p q) ∧
      Tendsto (fun n => cost E.G (f n)) atTop (𝓝 (cost E.G (weight (data E) p q))) := by
  have hd := (d_pos h).trans_le (db_ge h hb)
  refine ⟨major (data E) p q,major_smooth hd hp hq,?_,?_⟩
  · intro n s _ y hy
    rw [← db_eq h hb] at hy
    rw [major,full hd n hy,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
  have := intensity_finite h
  have hu : ∀ᵐ s ∂uniform, s ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs
  have hk (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
      ∀ᵐ s ∂uniform, ‖s * major (data E) p q n s y‖ ≤ cap (data E) p q := by
    filter_upwards [hu] with s hs
    have hz := major_bounds hp hq (data E) n hs hy
    rw [norm_of_nonneg (mul_nonneg hs.1 hz.1)]
    exact (mul_le_of_le_one_left hz.1 hs.2).trans hz.2
  have hn := (intensity_range h).mono fun _ hy => (d_pos h).le.trans hy.1
  unfold cost
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_of_dominated_convergence (μ:=E.ordinary.intensity)
    (fun _ => cap (data E) p q) ?_ (integrable_const _) ?_ ?_
  · intro n
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    unfold major ramp pos
    fun_prop
  · intro n
    filter_upwards [hn] with y hy
    exact (norm_integral_le_of_norm_le_const (hk n y hy)).trans_eq (by simp)
  · filter_upwards [hn] with y hy
    refine tendsto_integral_of_dominated_convergence (μ:=uniform)
      (fun _ => cap (data E) p q) ?_ (integrable_const _) (fun n => hk n y hy) ?_
    · intro n
      apply Continuous.aestronglyMeasurable
      unfold major ramp pos
      fun_prop
    · have ha : ∀ᵐ s ∂uniform, s ≠ 2*(y - (data E).db) := by
        apply ae_restrict_of_ae
        simp [ae_iff]
      filter_upwards [ha] with s hs
      exact tendsto_const_nhds.mul (major_limit hd p q (fun he => hs (by linarith)))

end Sharp.Prices.Early
