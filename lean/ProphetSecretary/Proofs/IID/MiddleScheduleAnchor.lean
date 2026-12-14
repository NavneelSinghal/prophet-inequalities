module

public import ProphetSecretary.Proofs.IID.MiddleScheduleFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the threshold of the constant offer from the terminal values. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Middle

def χ (l T K : ℝ) := exp (-l*(1-T)) + lower*l*exp (-l)/K

variable {l T K : ℝ}

theorem m_lt_χ (hl : 0 < l) (hk : 0 < K) : exp (-l*(1-T)) < χ l T K := by
  have hg : 0 < lower := by norm_num [lower]
  exact lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos hg hl) (exp_pos _)) hk)

theorem threshold_mem (hl : 0 < l) (hk : 0 < K) (hχ : χ l T K < 1) :
    T - log (χ l T K) / l ∈ Ioo T 1 := by
  have hm := m_lt_χ (T := T) hl hk
  have hp := (exp_pos _).trans hm
  constructor
  · linarith only [div_neg_of_neg_of_pos (log_neg hp hχ) hl]
  · rw [sub_lt_comm, lt_div_iff₀ hl]
    have h := log_lt_log (exp_pos _) hm
    rw [log_exp] at h
    linarith only [h]

namespace Equations

variable {r : Admission.Rule} {c : ℝ} {θ S k : ℝ → ℝ}

theorem Φ_late (h : Equations r l c θ S k) (hl : 0 < l)
    {t : ℝ} (ht : t ∈ Icc (θ l) 1) :
    r.Φ t = k l * exp (-l*(t - θ l)) := by
  have hc : (∫ x in θ l..t, r.b x) = (t-θ l) * l := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun x hx => h.tail x ⟨hx.1,hx.2.trans ht.2⟩
  rw [← h.Φθ (right_mem_Icc.mpr hl.le)]
  unfold Admission.Rule.Φ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.bc.intervalIntegrable (0:ℝ) (θ l)) (h.bc.intervalIntegrable (θ l) t),hc,← exp_add]
  ring_nf

theorem anchor (h : Equations r l c θ S k) (hl : 0 < l)
    (hχ : χ l (θ l) (k l) < 1) (hh : r.h = θ l - log (χ l (θ l) (k l))/l) :
    r.anchor = lower * exp (-l) := by
  have hk := h.kp l (right_mem_Icc.mpr hl.le)
  have ht : r.h ∈ Ioo (θ l) 1 := hh.symm ▸ threshold_mem hl hk hχ
  let F := fun t => -(k l * exp (-l*(t-θ l))) / l
  have hd : ∀ t ∈ uIcc r.h 1, HasDerivAt F (r.Φ t) t := by
    rw [uIcc_of_le ht.2.le]
    intro t hmem
    rw [h.Φ_late hl ⟨ht.1.le.trans hmem.1,hmem.2⟩]
    have d := (((((hasDerivAt_id' t).sub_const (θ l)).const_mul (-l)).exp.const_mul
      (k l)).neg.div_const l)
    convert d using 1
    field_simp
  have he : exp (-l*(r.h-θ l)) = χ l (θ l) (k l) := by
    have hu : -l*(r.h-θ l) = log (χ l (θ l) (k l)) := by
      rw [hh]
      field_simp
      ring
    rw [hu,exp_log ((exp_pos _).trans (m_lt_χ hl hk))]
  rw [Admission.Rule.anchor,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h.Φ_cont.intervalIntegrable _ _)]
  unfold F
  rw [he,χ]
  field_simp
  ring

theorem implements (h : Equations r l c θ S k) (hl : 0 < l) (hr : r.Valid l)
    (ht : r.Times l θ S) (hp : Continuous r.rejected)
    (hχ : χ l (θ l) (k l) < 1) (hh : r.h = θ l - log (χ l (θ l) (k l))/l)
    {H : ℝ} (he : H = l * (1-lower-r.rejected 1)) :
    Implements l H :=
  ⟨r,θ,S,hr,ht,h.anchor hl hχ hh,h.mass hp,he⟩

end Equations
end Sharp.IID.Middle
