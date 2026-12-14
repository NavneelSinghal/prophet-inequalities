module

public import ProphetSecretary.Proofs.FO.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Extreme
open Quad
variable {g u v : ℝ} {n : ℕ}

/- free-order.tex:1762–1799. Use u = exp(-r), as in Quad.J_eq.
Then density g u is P⋆(r), B g u is x(r), and time g u is Φ(x(r)). -/

def B (g u : ℝ) := ∫ s in (0:ℝ)..u, (density g s)^2
def time (g u : ℝ) := ∫ s in (0:ℝ)..u, density g s

lemma density_pos (hg : g ∈ Ioo (0:ℝ) 1) (u : ℝ) : 0 < density g u :=
  div_pos hg.1 (add_pos_of_pos_of_nonneg (sub_pos.mpr hg.2)
    (mul_nonneg hg.1.le (le_max_right _ _)))

lemma density_end (g : ℝ) : density g 1 = g := by
  rw [density_eq (by simp)]
  simp

lemma density_deriv (hg : g ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (density g) (log u * (density g u)^2) u := by
  have hd : 0 < 1-g+g*(u-u*log u) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hg.2)
      (mul_nonneg hg.1.le (sub_nonneg.mpr ((Real.mul_log_nonpos hu.1.le hu.2.le).trans hu.1.le)))
  have hi := hasDerivAt_id' u
  have he := (hasDerivAt_const u g).div
    (((hi.sub (hi.mul (hi.log hu.1.ne'))).const_mul g).const_add (1-g)) hd.ne'
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun s => g / (1-g+g*(s-s*log s))) ?_ ?_
  · convert he using 1
    rw [density_eq ⟨hu.1.le,hu.2.le⟩]
    dsimp
    have hu' := hu.1.ne'
    field_simp
    ring
  · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    exact density_eq ⟨hs.1.le,hs.2.le⟩ _

lemma density_anti (hg : g ∈ Ioo (0:ℝ) 1) : AntitoneOn (density g) (Icc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun s => log s*(density g s)^2)
    (convex_Icc 0 1) (density_cont hg).continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun _ hs => (density_deriv hg hs).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ hs => mul_nonpos_of_nonpos_of_nonneg (log_nonpos hs.1.le hs.2.le) (sq_nonneg _)

lemma B_deriv (hg : g ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (B g) ((density g u)^2) u := by
  have h := (density_cont hg).pow 2
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma time_deriv (hg : g ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (time g) (density g u) u :=
  intervalIntegral.integral_hasDerivAt_right ((density_cont hg).intervalIntegrable _ _)
    (density_cont hg).stronglyMeasurable.stronglyMeasurableAtFilter (density_cont hg).continuousAt

lemma B_mono (hg : g ∈ Ioo (0:ℝ) 1) : StrictMono (B g) :=
  strictMono_of_deriv_pos fun u => by rw [(B_deriv hg u).deriv]; exact pow_pos (density_pos hg u) _

lemma time_mono (hg : g ∈ Ioo (0:ℝ) 1) : StrictMono (time g) :=
  strictMono_of_deriv_pos fun u => by rw [(time_deriv hg u).deriv]; exact density_pos hg _

@[simp] lemma B_zero (g : ℝ) : B g 0 = 0 := by simp [B]
@[simp] lemma time_zero (g : ℝ) : time g 0 = 0 := by simp [time]

lemma B_mem (hg : g ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    B g u ∈ Icc 0 (B g 1) :=
  ⟨(B_zero g).ge.trans ((B_mono hg).monotone hu.1), (B_mono hg).monotone hu.2⟩

lemma B_pos (hg : g ∈ Ioo (0:ℝ) 1) : 0 < B g 1 := by
  simpa using B_mono hg (show (0:ℝ) < 1 by norm_num)

lemma time_end (hg : g ∈ Ioo (0:ℝ) 1) (hJ : J g = 1) : time g 1 = 1 :=
  (J_eq hg).symm.trans hJ

/-- Secant bounds for the limiting continuation curve. These will give a
telescoping error estimate when time is divided into intervals of length 1/n. -/
lemma B_incr (hg : g ∈ Ioo (0:ℝ) 1) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    B g v - B g u ∈ Icc ((time g v - time g u)*density g v)
      ((time g v - time g u)*density g u) := by
  have hp := density_cont hg
  have hq : Continuous (fun s => (density g s)^2) := hp.pow 2
  have H (s : ℝ) (hs : s ∈ Icc u v) :=
    show s ∈ Icc (0:ℝ) 1 from ⟨hu.trans hs.1, hs.2.trans hv⟩
  have hu' := H u ⟨le_rfl,huv⟩
  have hv' := H v ⟨huv,le_rfl⟩
  have he : B g v - B g u = ∫ s in u..v, (density g s)^2 := by
    unfold B
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hq.intervalIntegrable 0 u) (hq.intervalIntegrable u v)]
  have he' : time g v - time g u = ∫ s in u..v, density g s := by
    unfold time
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hp.intervalIntegrable 0 u) (hp.intervalIntegrable u v)]
  rw [he, he', ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  constructor
  · refine intervalIntegral.integral_mono_on huv ((hp.mul continuous_const).intervalIntegrable _ _)
      (hq.intervalIntegrable _ _) fun s hs => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (density_anti hg (H s hs) hv' hs.2) (density_pos hg s).le
  · refine intervalIntegral.integral_mono_on huv (hq.intervalIntegrable _ _)
      ((hp.mul continuous_const).intervalIntegrable _ _) fun s hs => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (density_anti hg hu' (H s hs) hs.1) (density_pos hg s).le

/-- The expected bounded maximum in the paper, expressed in the new coordinates. -/
def boundedMaximum (g : ℝ) := ∫ s in (0:ℝ)..1, (1-s) * (density g s)^2

lemma prophet_identity (hg : g ∈ Ioo (0:ℝ) 1) :
    g + boundedMaximum g = B g 1 / g := by
  have hp := density_cont hg
  have hq : Continuous (fun s => (density g s)^2) := hp.pow 2
  have hf : Continuous (fun s => (1-s)*(density g s)^2) :=
    (continuous_const.sub continuous_id).mul hq
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => t * density g t) ((density g s)^2/g - (1-s)*(density g s)^2) s := by
    convert (hasDerivAt_id' s).mul (density_deriv hg hs) using 1
    have hne := (density_pos hg s)
    rw [density_eq ⟨hs.1.le,hs.2.le⟩] at hne ⊢
    have hn := (div_pos_iff_of_pos_left hg.1).mp hne
    have hg' := hg.1
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_id.mul hp).continuousOn hd
    (((hq.div_const g).intervalIntegrable _ _).sub (hf.intervalIntegrable _ _))
  rw [intervalIntegral.integral_sub ((hq.div_const g).intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_div] at h
  simp only [Pi.mul_apply,id_eq,density_end,one_mul,zero_mul,sub_zero] at h
  unfold B boundedMaximum
  linarith

end Sharp.FO.Extreme
