module

public import ProphetSecretary.Proofs.IID.Criterion
public import ProphetSecretary.Proofs.IID.RankValue
import ProphetSecretary.Proofs.IID.RestrictedValue
import Mathlib.Tactic.Linarith

/-! For rates exceeding four, the common cutoff ignores all higher ranks.
As in iid/lower-bound.tex:53–72, compare cumulative selection probabilities
with the prophet on the *full* rank interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Sharp.Cloud

namespace Sharp.IID.Admission
open Ranked

variable {I : Ranked} {r : Policy} {g R : ℝ}

theorem truncate_cumulative (hr : I.legal r)
    (he : I.ℓ r =ᵐ[I.ranks] fun v => if v < 4 then g*exp (-v)+R else 0)
    {v : ℝ} (hv : v ∈ Icc 0 I.rate) :
    I.L r v = g*(1-exp (-(min v 4))) + min v 4 * R := by
  have hm : min v 4 ∈ Icc (0:ℝ) I.rate :=
    ⟨le_min hv.1 (by norm_num), (min_le_left _ _).trans hv.2⟩
  have he' : I.ℓ r =ᵐ[I.ranks] (Iio (4:ℝ)).indicator (fun z => g * win z + R) := by
    filter_upwards [he] with z hz
    simpa only [indicator, mem_Iio, win] using hz
  have hs : Iio (4:ℝ) ∩ Ioo 0 v = Ioo 0 (min v 4) := by
    ext z
    simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
    tauto
  rw [cumulative hr hv.2, integral_congr_ae (ae_restrict_of_ae he'),
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hs,
    integral_add (I.win_integrable.restrict.const_mul _) (integrable_const R), integral_const_mul,
    I.win_cumulative hm, integral_const, I.restrict_ranks hm.2, smul_eq_mul]
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hm.1]

theorem truncate_mass (hi : 4 < I.rate) (hr : I.legal r)
    (hb : I.β r = g*exp (-4))
    (he : I.ℓ r =ᵐ[I.ranks] fun v => if v < 4 then g*exp (-v)+R else 0) :
    1 - I.miss r = g + 4*R := by
  rw [total_ℓ hr, hb, ← cumulative_total hr,
    truncate_cumulative hr he ⟨I.hr.le, le_rfl⟩, min_eq_right hi.le]
  ring

theorem truncate (hi : 4 < I.rate) (hr : I.legal r) (hg : g ∈ Ioo 0 1)
    (hb : I.β r = g*exp (-4))
    (he : I.ℓ r =ᵐ[I.ranks] fun v => if v < 4 then g*exp (-v)+R else 0)
    (hR : 0 ≤ R) (hL : g ≤ g*(1-exp (-4))+4*R) : g ≤ I.ratio := by
  apply (le_div_iff₀ I.prophet_pos).mpr
  apply le_trans _ (earn_le hr)
  apply criterion_cumulative hr
  · rw [truncate_mass hi hr hb he]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
  intro v hv
  rw [truncate_cumulative hr he hv]
  rcases le_total v 4 with hv'|hv'
  · rw [min_eq_left hv']
    exact le_add_of_nonneg_right (mul_nonneg hv.1 hR)
  rw [min_eq_right hv']
  exact (mul_le_of_le_one_right hg.1.le (sub_le_self _ (exp_pos _).le)).trans hL

/-- At four the common cutoff estimate directly bounds the ordinary offer
probability 1 − miss − β. It also forces the excess density to be nonnegative. -/
theorem truncate_of_miss (hi : 4 < I.rate) (hr : I.legal r) (hg : g ∈ Ioo 0 1)
    (hb : I.β r = g*exp (-4))
    (he : I.ℓ r =ᵐ[I.ranks] fun v => if v < 4 then g*exp (-v)+R else 0)
    (hm : g ≤ 1 - I.miss r - g * exp (-4)) : g ≤ I.ratio := by
  rw [truncate_mass hi hr hb he] at hm
  exact truncate hi hr hg hb he (by linarith only [hm, mul_pos hg.1 (exp_pos (-4))])
    (by linarith only [hm])

end Sharp.IID.Admission
