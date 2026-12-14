module

public import ProphetSecretary.Proofs.Fixed.Durations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two eligibility moments and root bracketing in fix-num.tex:184–206.
The branch a ≤ r ≤ h is used throughout the certified root interval.
The four pieces of the integral correspond to the distinguished clock
arriving with remaining time in [0,a], [a,r], [r,h] or [h,1]. -/

open Real MeasureTheory Set intervalIntegral

@[expose] public section
noncomputable section
namespace Sharp.Fixed.Param

def len (a r h t : ℝ) :=
  if t ≤ a then pos (r-t) else max r (min h t)

def meanLen (a r h : ℝ) := r^2/2 + (1-a)*h - (h-a)^2/2

def halfSq (a r h : ℝ) :=
  (r^3 - (r-a)^3 + h^3 - r^3)/6 + ((r-a)*r^2 + (1-h)*h^2)/2

def cost (q a r h : ℝ) := 0.72*q - meanLen a r h + (1-q)*halfSq a r h

variable {a r h l : ℝ}

private theorem piece {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (he : ∀ t ∈ Ioc a b, f t = g t) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  have he' : EqOn f g (uIoc a b) := by
    rw [uIoc_of_le hab]; exact fun t ht => he t ht
  exact ⟨IntervalIntegrable.congr he'.symm (hg.intervalIntegrable a b),
    integral_congr_ae (Filter.Eventually.of_forall (fun _ ht => he' ht))⟩

theorem moment (ha : 0 ≤ a) (har : a ≤ r) (hrh : r ≤ h) (hh : h ≤ 1) (n : ℕ) :
    IntervalIntegrable (fun t => len a r h t ^ n) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, len a r h t ^ n) =
      (r^(n+1)-(r-a)^(n+1))/((n:ℝ)+1) + (r-a)*r^n +
        (h^(n+1)-r^(n+1))/((n:ℝ)+1) + (1-h)*h^n := by
  let f := fun t => len a r h t ^ n
  obtain ⟨i₀, e₀⟩ := piece (f := f) (g := fun t => (r-t)^n) ha
    ((continuous_const.sub continuous_id).pow n) (fun t ht => by
      simp [f, len, ht.2, pos, max_eq_left (sub_nonneg.mpr (ht.2.trans har))])
  obtain ⟨i₁, e₁⟩ := piece (f := f) (g := fun _ => r^n) har continuous_const
    (fun t ht => by simp [f, len, not_le.mpr ht.1,
      max_eq_left ((min_le_right h t).trans ht.2)])
  obtain ⟨i₂, e₂⟩ := piece (f := f) (g := fun t => t^n) hrh (continuous_id.pow n)
    (fun t ht => by simp [f, len, not_le.mpr (har.trans_lt ht.1),
      min_eq_right ht.2, max_eq_right ht.1.le])
  obtain ⟨i₃, e₃⟩ := piece (f := f) (g := fun _ => h^n) hh continuous_const
    (fun t ht => by simp [f, len, not_le.mpr ((har.trans hrh).trans_lt ht.1),
      min_eq_left ht.1.le, max_eq_right hrh])
  refine ⟨((i₀.trans i₁).trans i₂).trans i₃, ?_⟩
  rw [← integral_add_adjacent_intervals ((i₀.trans i₁).trans i₂) i₃,
    ← integral_add_adjacent_intervals (i₀.trans i₁) i₂,
    ← integral_add_adjacent_intervals i₀ i₁, e₀, e₁, e₂, e₃,
    integral_comp_sub_left (fun t => t^n) r, sub_zero, integral_pow, integral_pow,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]

theorem firstMoment (ha : 0 ≤ a) (har : a ≤ r) (hrh : r ≤ h) (hh : h ≤ 1) :
    (∫ t in (0:ℝ)..1, len a r h t) = meanLen a r h := by
  have hx := (moment ha har hrh hh 1).2
  simp only [pow_one] at hx
  rw [hx]
  unfold meanLen
  push_cast
  ring

theorem secondMoment (ha : 0 ≤ a) (har : a ≤ r) (hrh : r ≤ h) (hh : h ≤ 1) :
    (∫ t in (0:ℝ)..1, len a r h t ^ 2)/2 = halfSq a r h := by
  rw [(moment ha har hrh hh 2).2]
  unfold halfSq
  push_cast
  ring

theorem cost_eq (hl : 0 < l) (hu : l < 1) (ha : 0 < a) (har : a ≤ r)
    (hr : r ≤ 1) :
    C₁ l a ((affine l a).U r) = cost (exp (-l)) a r (spent l a r) := by
  have hlt : l*r < 1 := by linarith [mul_le_mul_of_nonneg_left hr hl.le]
  obtain ⟨hs, hs'⟩ := spent_bounds hl ha har hlt hr
  have he : (affine l a).totalLength ((affine l a).U r) = len a r (spent l a r) := by
    funext t
    unfold Schedule.totalLength
    rw [pending_duration hl hu ha har hr, spent_duration hl ha har hlt]
    rfl
  unfold C₁
  dsimp only
  rw [he, firstMoment ha.le har hs hs', mul_div_assoc, secondMoment ha.le har hs hs']
  rfl

theorem cost_cont (hl : 0 < l) (hu : l < 1) (ha : 0 < a) :
    ContinuousOn (fun r => cost (exp (-l)) a r (spent l a r)) (Icc a 1) := by
  have hs := spent_cont hl hu ha
  unfold cost meanLen halfSq
  fun_prop

/-- In the appendix, zₗ and zₕ are marks, and their pending durations
are the coordinates used here. Both bounds concern the same explicit
threshold. The extra cutoff check is needed only for a = 0.5. -/
theorem root_of_bracket (hl : 0 < l) (hu : l < 1) (ha : 0 < a)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (ht : t < 1)
    (hsC : 0 ≤ cost (exp (-l)) a s (spent l a s))
    (htC : cost (exp (-l)) a t (spent l a t) ≤ 0)
    (htU : a = 0.5 → u l 0.5 < u l 0.565*(1-l*(affine l a).U t)) :
    ∃ z, reference l a z ∧ (a = 0.5 → u l 0.5 < u l 0.565*(1-l*z)) := by
  have hc := (cost_cont hl hu ha).mono (Icc_subset_Icc has ht.le)
  obtain ⟨r, hr, hC⟩ := intermediate_value_Icc' hst hc (show (0:ℝ) ∈ _ from ⟨htC, hsC⟩)
  have har := has.trans hr.1
  have hr₁ := hr.2.trans_lt ht
  refine ⟨(affine l a).U r, ⟨pending_pos hl ha har, ?_, ?_⟩, ?_⟩
  · rw [cost_eq hl hu ha har hr₁.le]
    exact hC
  · rw [pending_duration hl hu ha har hr₁.le]
    exact ⟨har, hr₁⟩
  · intro h
    have hv : (affine l a).U r ≤ (affine l a).U t := by
      rcases hr.2.eq_or_lt with he|hlt
      · rw [he]
      exact (mono_after hl ha har hlt (by linarith [mul_lt_mul_of_pos_left ht hl])).le
    have hu₀ : 0 ≤ u l 0.565 :=
      div_nonneg (sub_nonneg.mpr (one_le_exp (by positivity))) hl.le
    exact (htU h).trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hv hl.le) 1) hu₀)

end Sharp.Fixed.Param
