module

public import ProphetSecretary.Proofs.Windows.SingleAverage
import Mathlib.Tactic.Linarith

/-! Comparison of the time and kernel integrands when both the profile
and the right endpoint increase. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.StripDP.Star
open Single

variable {F G : Fn} {X Y Y₀ Y₁ g : ℝ} {p : Weights}

theorem g_bounds (hp : p.valid g) (hb : p.between g G) (hy : Y ∈ unit)
    (h0 : Y₀ ∈ unit) (h1 : Y₁ ∈ unit) (hl : Y₀ ≤ Y) (hu : Y ≤ Y₁) :
    p.L Y₁ ≤ G Y ∧ G Y ≤ p.U Y₀ :=
  ⟨(hp.2.2.1 hy h1 hu).trans (hb Y hy).2.1,
    (hb Y hy).2.2.trans (hp.2.2.2.1 h0 hy hl)⟩

theorem zeta_compare (hc : ContinuousOn F unit) (hg : Positive G 1 Y)
    (hle : ∀ t ∈ unit, F t ≤ G t) (hx : X ∈ Icc 0 Y) {v : ℝ} (hv : v ∈ Icc 0 X) :
    ζ G 1 Y v ≤ ζ F 1 X v := by
  refine le_trans ?_ (zeta_le hg.cont hc hle zero_le_one (hg.sub hx) hv)
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ zero_le_one) _
  exact intervalIntegral.integral_mono_interval le_rfl hv.2 hx.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hm =>
      (hg.pos _ (hg.sub ⟨hv.1.trans hm.1.le,hm.2⟩)).le)
    ((hg.cont.mono (Icc_subset_Icc hv.1 hg.hy.2)).intervalIntegrable_of_Icc
      (hv.2.trans hx.2))

theorem positive_of_le (hc : ContinuousOn F unit) (hp : ∀ t ∈ unit, 0 < F t)
    (hg : Positive G 1 Y) (hle : ∀ t ∈ unit, F t ≤ G t) (hx : X ∈ Icc 0 Y) :
    Positive F 1 X :=
  ⟨hc, zero_le_one, hg.sub hx, hp, fun v hv =>
    (hg.zpos v ⟨hv.1,hv.2.trans hx.2⟩).trans_le (zeta_compare hc hg hle hx hv)⟩

theorem dens_le (hf : Positive F 1 X) (hg : Positive G 1 Y)
    (hle : ∀ t ∈ unit, F t ≤ G t) (hxy : X ≤ Y) {v : ℝ} (hv : v ∈ Icc 0 X) :
    dens F 1 X v ≤ dens G 1 Y v := by
  have hp := hg.zpos v ⟨hv.1,hv.2.trans hxy⟩
  exact one_div_le_one_div_of_le (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le (zeta_compare hf.cont hg hle ⟨hf.hy.1,hxy⟩ hv) _)

def theta (G : Fn) (Y : ℝ) := ∫ v in (0:ℝ)..Y, 1 / ζ G 1 Y v

theorem theta_lt (hf : Positive F 1 X) (hg : Positive G 1 Y)
    (hle : ∀ t ∈ unit, F t ≤ G t) (hxy : X < Y) : theta F X < theta G Y := by
  have hc : ContinuousOn (fun v => 1/ζ G 1 Y v) (Icc 0 Y) :=
    continuousOn_const.div hg.zcont fun v hv => (hg.zpos v hv).ne'
  have hi := (hc.mono (Icc_subset_Icc le_rfl hxy.le)).intervalIntegrable_of_Icc
    (μ := volume) hf.hy.1
  have hj := (hc.mono (Icc_subset_Icc hf.hy.1 le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) hxy.le
  have hu : IntervalIntegrable (fun v => 1/ζ F 1 X v) volume 0 X :=
    (continuousOn_const.div hf.zcont fun v hv =>
      (hf.zpos v hv).ne').intervalIntegrable_of_Icc hf.hy.1
  have hb : (∫ _ in X..Y, (1:ℝ)) ≤ ∫ v in X..Y, 1/ζ G 1 Y v := by
    refine intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const hj fun v hv => ?_
    have hm : v ∈ Icc 0 Y := ⟨hf.hy.1.trans hv.1,hv.2⟩
    have hm' := zeta_mono hg.cont (fun z hz => (hg.pos z hz).le) hg.hb hg.hy hm
      (right_mem_Icc.mpr hg.hy.1) hv.2
    rw [zeta_end] at hm'
    exact (one_le_div (hg.zpos v hm)).mpr hm'
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hb
  rw [theta,theta,← intervalIntegral.integral_add_adjacent_intervals hi hj]
  refine lt_of_le_of_lt (intervalIntegral.integral_mono_on hf.hy.1 hu hi ?_)
    (lt_add_of_pos_right _ ((sub_pos.mpr hxy).trans_le hb))
  exact fun v hv => one_div_le_one_div_of_le (hg.zpos v ⟨hv.1,hv.2.trans hxy.le⟩)
    (zeta_compare hf.cont hg hle ⟨hf.hy.1,hxy.le⟩ hv)

end Sharp.Windows.StripDP.Star
