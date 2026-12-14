module

public import ProphetSecretary.Proofs.IID.Online
import ProphetSecretary.Proofs.IID.Ranks
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Ranked

open Cloud

variable {I : Ranked} {r : Policy} {g : ℝ}

theorem measurable_ℓ (hr : I.legal r) : Measurable (I.ℓ r) := by
  rw [funext (I.ℓ_uniform r)]
  exact (StronglyMeasurable.integral_prod_left'
    (measurable_accept hr none).stronglyMeasurable).measurable

def excess (I : Ranked) (v : ℝ) := I.x v - I.d

theorem excess_positive (I : Ranked) (w : ℝ → ℝ) : 0 ≤ᵐ[I.weighted w] I.excess :=
  Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    (I.higher.mono fun _ h => sub_nonneg.mpr h.le)

theorem weighted_excess (I : Ranked) {w : ℝ → ℝ} (hw : Measurable w)
    (hn : ∀ v, 0 ≤ w v) (hi : Integrable w I.ranks)
    (hx : Integrable (fun v => w v * I.x v) I.ranks) :
    Integrable I.excess (I.weighted w) ∧
    (∫ v, I.excess v ∂I.weighted w) =
      (∫ v, w v * I.x v ∂I.ranks) - (∫ v, w v ∂I.ranks)*I.d := by
  have he : (fun v => w v * I.excess v) =
      (fun v => w v * I.x v - w v * I.d) := by
    funext v
    exact mul_sub _ _ _
  constructor
  · apply I.weighted_integrable hw hn
    rw [he]
    exact hx.sub (hi.mul_const _)
  · rw [I.weighted_integral hw hn, he, integral_sub hx (hi.mul_const I.d),
      integral_mul_const]

/-- At each reward level the ordinary ranks above it form the initial interval
used in the cumulative comparison of lower-bound.tex:20. -/
theorem excess_tail (hr : I.legal r)
    (h : ∀ v ∈ Icc 0 I.rate, g*(1-exp (-v)) ≤ I.L r v) (z : ℝ) :
    g*(I.weighted win).real {v | z < I.excess v} ≤
      (I.weighted (I.ℓ r)).real {v | z < I.excess v} := by
  obtain ⟨a,ha,he⟩ := I.rank_interval (z + I.d)
  have he' : {v | z < I.excess v} = I.x ⁻¹' Ioi (z + I.d) := by
    ext v
    exact lt_sub_iff_add_lt
  rw [he', I.weighted_real I.win_integrable win_nonneg (I.measurable measurableSet_Ioi),
    I.weighted_real (ℓ_integrable hr) (fun v => (ℓ_unit hr v).1) (I.measurable measurableSet_Ioi),
    setIntegral_congr_set he, setIntegral_congr_set he, I.win_cumulative ha,
    ← cumulative hr ha.2]
  exact h a ha

theorem criterion_cumulative (hr : I.legal r) (hg : g ≤ 1 - I.miss r)
    (h : ∀ v ∈ Icc 0 I.rate, g*(1-exp (-v)) ≤ I.L r v) :
    g*I.game.P ≤ I.earn r := by
  obtain ⟨hp,hep⟩ := I.weighted_excess win_measurable win_nonneg I.win_integrable I.win_weight_integrable
  obtain ⟨hs,hes⟩ := I.weighted_excess (measurable_ℓ hr) (fun v => (ℓ_unit hr v).1)
    (ℓ_integrable hr) (ℓ_weight_integrable hr)
  have hp0 := I.excess_positive win
  have hs0 := I.excess_positive (I.ℓ r)
  have hcmp : g * (∫ v, I.excess v ∂I.weighted win) ≤ ∫ v, I.excess v ∂I.weighted (I.ℓ r) := by
    rw [hp.integral_eq_integral_meas_lt hp0, hs.integral_eq_integral_meas_lt hs0,
      ← integral_const_mul]
    exact integral_mono ((Finite.exceed_integrable hp hp0).const_mul g)
      (Finite.exceed_integrable hs hs0) (excess_tail hr h)
  rw [hep, hes, I.win_total] at hcmp
  rw [earn_eq hr, I.prophet_value]
  rw [total_ℓ hr] at hg
  nlinarith only [hcmp, mul_le_mul_of_nonneg_right hg I.hd]

theorem criterion_density (hr : I.legal r)
    (hb : g*exp (-I.rate) ≤ I.β r) (h : ∀ᵐ v ∂I.ranks, g*exp (-v) ≤ I.ℓ r v) :
    g*I.game.P ≤ I.earn r := by
  have hc (v : ℝ) (hv : v ∈ Icc 0 I.rate) : g*(1-exp (-v)) ≤ I.L r v := by
    rw [cumulative hr hv.2, ← I.win_cumulative hv, ← integral_const_mul]
    exact setIntegral_mono_ae (I.win_integrable.const_mul g).integrableOn
      (ℓ_integrable hr).integrableOn h
  have hh := hc I.rate ⟨I.hr.le,le_rfl⟩
  rw [cumulative_total hr] at hh
  apply criterion_cumulative hr _ hc
  rw [total_ℓ hr]
  linarith

end Sharp.IID.Ranked

