module

public import ProphetSecretary.Proofs.Fixed.RankInfimum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
open intervalIntegral
variable {f : Fn} {a b x y M q : ℝ}

/-- The upper second derivative bound of fix-num.tex:329, including
functions with jumps in the first derivative. -/
def Upper (M : ℝ) (s : Set ℝ) (f : Fn) :=
  ConcaveOn ℝ s (fun t => f t - M*t^2/2)

theorem secant {s : Set ℝ} (hc : Upper M s f) (ha : a ∈ s) (hb : b ∈ s)
    (hx : x ∈ Icc a b) (hM : 0 ≤ M) (h₁ : q ≤ f a) (h₂ : q ≤ f b) :
    q - M*(b-a)^2/8 ≤ f x := by
  rw [← segment_eq_Icc (hx.1.trans hx.2),segment_eq_image] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  have hn := sub_nonneg.mpr ht.2
  have he := hc.2 ha hb hn ht.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ ht.1,
    mul_nonneg hM (sq_nonneg ((b-a)*(2*t-1)))]

private theorem symmetric (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hq : ∀ t ∈ Icc a b, q ≤ f t + f (a+b-t)) :
    (b-a)*q ≤ 2*(∫ t in a..b, f t) := by
  have he := hf.symm.comp_sub_left (a+b)
  rw [add_sub_cancel_right,add_sub_cancel_left] at he
  have hh := integral_mono_on hab (intervalIntegrable_const (c:=q)) (hf.add he) hq
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add hf he,
    integral_comp_sub_left,add_sub_cancel_right,add_sub_cancel_left] at hh
  linarith

theorem midpoint_estimate {s : Set ℝ} (hc : ConvexOn ℝ s (fun t => f t + M*t^2/2))
    (hf : IntervalIntegrable f volume a b) (hab : a ≤ b) (hs : Icc a b ⊆ s) :
    (b-a) * (f ((a+b)/2) - M*(b-a)^2/24) ≤ ∫ t in a..b, f t := by
  have hp : IntervalIntegrable (fun t => M*t^2/2) volume a b := by
    exact (show Continuous (fun t : ℝ => M*t^2/2) by fun_prop).intervalIntegrable _ _
  have hh := symmetric (q:=2*(f ((a+b)/2) + M*((a+b)/2)^2/2)) hab (hf.add hp)
    (fun t ht => by
      have hv : a+b-t ∈ Icc a b := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have he := hc.2 (hs ht) (hs hv) (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      simp only [smul_eq_mul,show 1/2*t + 1/2*(a+b-t) = (a+b)/2 by ring] at he
      linarith only [he])
  rw [intervalIntegral.integral_add hf hp,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow] at hh
  push_cast at hh
  linarith only [hh]

theorem trapezoid_estimate {s : Set ℝ} (hc : Upper M s f)
    (hf : IntervalIntegrable f volume a b) (hab : a ≤ b) (ha : a ∈ s) (hb : b ∈ s) :
    (b-a) * ((f a + f b)/2 - M*(b-a)^2/12) ≤ ∫ t in a..b, f t := by
  have hp : IntervalIntegrable (fun t => M*t^2/2) volume a b := by
    exact (show Continuous (fun t : ℝ => M*t^2/2) by fun_prop).intervalIntegrable _ _
  have hh := symmetric (q:=f a-M*a^2/2+(f b-M*b^2/2)) hab (hf.sub hp)
    (fun t ht => by
      rw [← segment_eq_Icc hab,segment_eq_image] at ht
      obtain ⟨r,hr,rfl⟩ := ht
      have hn := sub_nonneg.mpr hr.2
      have h₁ := hc.2 ha hb hn hr.1 (sub_add_cancel _ _)
      have h₂ := hc.2 hb ha hn hr.1 (sub_add_cancel _ _)
      simp only [smul_eq_mul] at h₁ h₂ ⊢
      rw [show a+b-((1-r)*a+r*b) = (1-r)*b+r*a by ring]
      linarith only [h₁,h₂])
  rw [intervalIntegral.integral_sub hf hp,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow] at hh
  push_cast at hh
  linarith only [hh]

end Sharp.Fixed.DirectCheck
