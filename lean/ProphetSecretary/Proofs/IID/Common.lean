module

public import ProphetSecretary.Proofs.IID.CommonOffer
public import ProphetSecretary.Proofs.IID.AdmissionTruncate
import ProphetSecretary.Proofs.IID.MiddleDensity
import Mathlib.Tactic.Linarith

/-! The common cutoff on the two exterior ranges, iid/lower-bound.tex:80–137.
Feasibility and the two scalar probability bounds are supplied separately. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
namespace Sharp.IID.Common
open Admission Ranked

variable {g l : ℝ} {b : ℝ → ℝ} {I : Ranked}

namespace Cut
variable (hb : Cut g l b)
include hb

theorem times (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (ht : θ g l ≤ h g l) :
    (rule g l b).Times l (θ g) (θ g) := by
  have hm (v : ℝ) (hv : v ∈ Icc 0 l) : θ g v ∈ Icc (0:ℝ) 1 :=
    ⟨θ_nn hg hv.1, ((θ_mono hg).monotoneOn hv.1 hl.le hv.2).trans (ht.trans (h_le hg hl))⟩
  have ha (t : ℝ) (ht' : t ∈ Ioo 0 1) (v : ℝ) (hv : v ∈ Ioo 0 l) :=
    hb.admit t ht'.1.le v (Ioo_subset_Icc_self hv)
  exact ⟨hm,hm,ha,ha⟩

/-- Until all ordinary ranks are admitted, the two states together have
probability Φ of still being active. Integrating between admission times
therefore gives the difference in selection densities. -/
theorem match_density (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (ht : θ g l ≤ h g l)
    (v : ℝ) (hv : v ∈ Icc 0 l) :
    (rule g l b).density (θ g) (θ g) 0 - (rule g l b).density (θ g) (θ g) v =
    g*(1-exp (-v)) := by
  have hc : Continuous (fun t => (1-t)*(rule g l b).Φ t) :=
    (continuous_const.sub continuous_id').mul hb.Φ_cont
  have hr : Continuous (rule g l b).rejected := by
    rw [funext hb.rejected]
    exact (continuous_id'.min continuous_const).mul hb.Φ_cont
  rw [← hb.mass hg hv, Admission.Rule.density, Admission.Rule.density, θ_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (θ g v))
      (hc.intervalIntegrable _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable 0 (θ g v))
      (hr.intervalIntegrable _ 1)]
  have he : (∫ t in (0:ℝ)..θ g v, (1-t)*(rule g l b).Φ t) +
      (∫ t in (0:ℝ)..θ g v, (rule g l b).rejected t) =
       ∫ t in (0:ℝ)..θ g v, (rule g l b).Φ t := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (θ_nn hg hv.1)]
    intro t htv
    have hu := htv.2.trans (((θ_mono hg).monotoneOn hv.1 hl.le hv.2).trans ht)
    simp only [hb.rejected, min_eq_left hu]
    ring
  linarith only [he]

theorem capped_density (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (ht : θ g l ≤ h g l)
    (hi : l ≤ I.rate) :
    ∃ R : ℝ, I.ℓ (rule g l b).policy =ᵐ[I.ranks]
      fun v => if v < l then g*exp (-v)+R else 0 := by
  refine ⟨(rule g l b).density (θ g) (θ g) 0 - g, ?_⟩
  have hr := hb.valid hg hl ht hi
  filter_upwards [I.ranks_ae, I.ranks.ae_ne l] with v hv hne
  rcases hne.lt_or_gt with hv'|hv'
  · rw [ite_eq_left hv', ← Admission.Rule.density_eq_of_mem hr (hb.times hg hl ht)
      hi ⟨hv.1,hv'⟩]
    linarith only [hb.match_density hg hl ht v ⟨hv.1.le,hv'.le⟩]
  rw [ite_eq_right hv'.not_gt, ℓ_uniform]
  apply integral_eq_zero_of_ae
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hu] with t ht'
  rw [Admission.Rule.accept hr ht' hv]
  have hn := not_le.mpr ((hb.mem t).2.trans_lt hv')
  simp [rule, ind, hn]

end Cut

/-- At the actual rate, the mass identity converts the bound on the miss
probability directly into the guarantee. -/
theorem guarantee (hg : g ∈ Ioo (0:ℝ) 1) (ht : θ g I.rate ≤ h g I.rate)
    (hm : h g I.rate * A g I.rate ≤ 1 - g) : g ≤ I.ratio := by
  obtain ⟨b,hb⟩ := cut_exists hg I.hr.le
  have hr := Admission.Rule.legal (hb.valid hg I.hr ht (le_refl I.rate))
  have hd := Admission.Rule.density_eq (hb.valid hg I.hr ht (le_refl I.rate))
    (hb.times hg I.hr ht)
  have he := mass_formula hr _ hd (hb.beta hg I.hr ht (le_refl I.rate))
    (hb.match_density hg I.hr ht)
  refine (le_div_iff₀ I.prophet_pos).mpr ((he.2 ?_).trans (earn_le hr))
  rw [hb.miss hg I.hr ht (le_refl I.rate)]
  exact hm

/-- At larger rates use the same common schedule as at four, with zero
selection probability on the discarded ranks. -/
theorem above_four (hg : g ∈ Ioo (0:ℝ) 1) (ht : θ g 4 ≤ h g 4)
    (hf : g ≤ 1 - h g 4 * A g 4 - g*exp (-4)) (hi : 4 < I.rate) :
    g ≤ I.ratio := by
  have hl : (0:ℝ) < 4 := by norm_num
  obtain ⟨b,hb⟩ := cut_exists hg hl.le
  obtain ⟨R,he⟩ := hb.capped_density hg hl ht hi.le
  apply truncate_of_miss hi (Admission.Rule.legal (hb.valid hg hl ht hi.le)) hg
    (hb.beta hg hl ht hi.le) he
  rw [hb.miss hg hl ht hi.le]
  exact hf

theorem exterior (hg : g ∈ Ioo (0:ℝ) 1)
    (hc : ∀ l ∈ Ioc (0:ℝ) 4, l ≤ 0.30 ∨ 0.55 ≤ l → θ g l ≤ h g l ∧ h g l * A g l ≤ 1 - g)
    (hf : g ≤ 1 - h g 4 * A g 4 - g*exp (-4)) (I : Ranked)
    (hi : I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate) : g ≤ I.ratio := by
  rcases le_or_gt I.rate 4 with hu|hu
  · obtain ⟨ht,hm⟩ := hc I.rate ⟨I.hr,hu⟩ hi
    exact guarantee hg ht hm
  · exact above_four hg (hc 4 ⟨by norm_num,le_rfl⟩ (.inr (by norm_num))).1 hf hu

end Sharp.IID.Common
