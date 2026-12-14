module

public import ProphetSecretary.Proofs.Games.MomentLaw
public import ProphetSecretary.Proofs.Games.MomentWait
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Consequences of cap:variance in ps/cap.tex, Lemma lem:moment. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

variable {E : Normal}

theorem lower_numeric (hc : 0.72 ≤ c) (hu : c < 1) :
    1.3606 < c/sqrt (1-c) := by
  have hp := sub_pos.mpr hu
  rw [lt_div_iff₀ (sqrt_pos.mpr hp)]
  have he := sq_sqrt hp.le
  have h₀ : 0.72^2 ≤ c^2 := pow_le_pow_left₀ (by norm_num) hc 2
  exact lt_of_mul_self_lt_mul_self₀ (by linarith : 0 ≤ c) (by nlinarith)

theorem upper_numeric (h : E.valid) (hc : 0 ≤ c) (hu : c < 0.72263539)
    (hq : 0.52205 < E.q) : E.G.V < 1.93 := by
  have h₁ := wait_bound h hc
  by_contra! h₂
  linarith only [h₁,hu,h₂,mul_le_mul_of_nonneg_left hq.le hc,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-c by linarith)]

theorem rate_lower (h : E.valid) (hc : 0 ≤ c) (hu : c < 0.72263539)
    (hv : 1.3606 < E.G.V) : 0.04 < E.rate := by
  have h₁ := wait_bound h hc
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  by_contra! h₂
  unfold Normal.rate at h₂
  have h₃ : 0.96 ≤ E.q := by linarith only [h₂,log_le_sub_one_of_pos hq]
  linarith only [h₁,hu,hv,mul_le_mul_of_nonneg_left h₃ hc,
    mul_le_mul_of_nonneg_left hv.le (show 0 ≤ 1-c by linarith)]

theorem truncated_moment (E : Normal) (h : E.valid) (hc : 0.72 ≤ c)
    (hu : c < 0.72263539) (hq : 0.52205 < E.q ∧ E.rate ∈ Ioo 0 0.65)
    (hv : variance_bound E.G) :
    (∀ A : Set Sample, MeasurableSet A → 0 < E.G.sample.real A →
      let β := E.G.sample.real A
      sqrt (1+c*β^2/(1-c))-1 ≤ ∫ ω in A, E.G.M ω ∂E.G.sample) ∧
    c/sqrt (1-c) ≤ E.G.V ∧ 1.3606 < c/sqrt (1-c) ∧ E.G.V < 1.93 ∧
    E.rate ∈ Ioo 0.04 0.65 := by
  have hc₀ : 0 < c := by linarith
  have hc₁ : c < 1 := by linarith
  have hb := h.2.2.2.1
  have := sample_prob hb
  have he := event_bound hb hc₀ hc₁ (shortfall_bound h hc₀.le hc₁.le hv)
  have hm := he univ (by rw [probReal_univ]; exact zero_lt_one)
  have hs : (1:ℝ) + c*1^2/(1-c) = 1/(1-c) := by
    have := sub_pos.mpr hc₁
    field_simp
    ring
  rw [probReal_univ,setIntegral_univ,hs,sqrt_div zero_le_one,sqrt_one] at hm
  have hl : c/sqrt (1-c) ≤ E.G.V := by
    rw [h.1.2.2,h.2.2.2.2.1,← mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm]) hc₀.le
  have hn := lower_numeric hc hc₁
  exact ⟨fun A _ => he A,hl,hn,upper_numeric h hc₀.le hu hq.1,
    rate_lower h hc₀.le hu (hn.trans_le hl), hq.2.2⟩

end Sharp.PS.Moment
