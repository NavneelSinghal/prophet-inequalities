module

public import ProphetSecretary.Thresholds
public import ProphetSecretary.Proofs.Prices.ConditionalScalar
import all ProphetSecretary.Proofs.Prices.ConditionalCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Running term in fix.tex:946–948. The generating function is independent
of the comparison level, so the chord estimate from ran.tex applies with
no change. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed
open PS Prices

variable {E : Normal} {S : Set ℕ} {s : ℝ}

theorem raw_generating (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Ioc 0 1) :
    E.generating S s 1 ≤ exp E.rate := by
  have hh := Conditional.gen_bound h hS hs
  rw [Normal.rate,exp_neg,exp_log (Area.q_range h).1]
  rw [one_div,add_sub_cancel] at hh
  exact hh

theorem raw_chord (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Ioc 0 1) :
    (∫ z in (0:ℝ)..1, E.generating S s z) ≤ 1 + odds E.rate/2 := by
  have hq := (Area.q_range h).1
  refine (First.generating_integral_mono (S := E.ordinary.active) (Cutoff.unit h) (fun _ hi => hi.1)
    (right_mem_Ioc.mpr zero_lt_one) (Cutoff.labels h) hS hs).trans ?_
  rw [odds,Normal.rate,exp_neg,exp_log hq]
  apply le_of_mul_le_mul_left _ hq
  have hh : E.q * (∫ z in (0:ℝ)..1, E.generating E.ordinary.active 1 z) ≤
      (1+E.q)/2 := Conditional.duration h
  linarith only [hh,mul_inv_cancel₀ hq.ne']

end Sharp.Fixed
