module

public import ProphetSecretary.Proofs.Windows.Envelope

/-! The one-label inequality win:live (win.tex:373–406). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile
open Percentile Length

def Live (y b : ℝ) (E : Fn) (z p v : ℝ) : Prop :=
  (∀ t ∈ Icc 0 y, 0 < exp (-b*v) - p*E t) ∧
  v + (∫ t in (0:ℝ)..y, p/(exp (-b*v) - p*E t)) ≤ z

variable {n : ℕ} {A : System n} {U Uc : Fn} {y : ℝ}

namespace Upper
variable (h : Upper A U Uc)
include h

lemma live (hy : y ∈ Ioo (0:ℝ) 1) (i : Fin n) :
    Live y (rate A.g y U) (gap A.g y U Uc) (A.mass y i) (chance A y i) (excess A y i) := by
  let b := rate A.g y U
  let E := gap A.g y U Uc
  let p := chance A y i
  let v := excess A y i
  let D (t : ℝ) := exp (-b*v) - p*E t
  have ha := h.base
  have hy' := Ioo_subset_Icc_self hy
  have hp : 0 ≤ p := (chance_unit i y).1
  have hsub : Icc 0 y ⊆ unit := Icc_subset_Icc le_rfl hy.2.le
  have hd (t : ℝ) (ht : t ∈ Icc 0 y) : A.B i (A.time t) ≤ D t := by
    have hh := time_mono ha (hsub ht) hy' ht.2
    have hl := intervalIntegral.integral_mono_on hh intervalIntegrable_const
      (density_int A i _ _) (fun u hu => (tail_anti _ hu.2 : density A i (A.time y) ≤ density A i u))
    rw [intervalIntegral.integral_const, smul_eq_mul, ← (regular ha).bound.B_diff i hh,
      ← density, density_eq ha i hy', mul_comm] at hl
    have hlo := (mul_le_mul_of_nonneg_left (h.gap_bound hy ht) hp).trans hl
    exact le_sub_comm.mpr (hlo.trans (sub_le_sub_right (B_exp ha i hy (h.rate_bound hy)) _))
  have hpos (t : ℝ) (ht : t ∈ Icc 0 y) := (Bpos ha i (time_nonneg ha (hsub ht))).trans_le (hd t ht)
  refine ⟨hpos, ?_⟩
  have he : ContinuousOn D (Icc 0 y) :=
    continuousOn_const.sub (continuousOn_const.mul (h.envelope hy).cont)
  have hc : ContinuousOn (fun t => p / D t) (Icc 0 y) :=
    continuousOn_const.div he (fun t ht => (hpos t ht).ne')
  have hB : ContinuousOn (fun t => p * (A.B i (A.time t))⁻¹) (Icc 0 y) :=
    continuousOn_const.mul ((((regular ha).bound.B_lipschitz i).continuous.comp_continuousOn
      ((time_cont ha).mono hsub)).inv₀ (fun t ht => (Bpos ha i (time_nonneg ha (hsub ht))).ne'))
  have hle := intervalIntegral.integral_mono_on hy.1.le
    ((hc.mono (by rw [uIcc_of_le hy.1.le])).intervalIntegrable (μ := volume))
    ((hB.mono (by rw [uIcc_of_le hy.1.le])).intervalIntegrable)
    (fun t ht => (div_le_div_of_nonneg_left hp (Bpos ha i (time_nonneg ha (hsub ht))) (hd t ht)).trans_eq
      (div_eq_mul_inv _ _))
  rw [intervalIntegral.integral_const_mul, x_integral ha i hy'] at hle
  refine (add_le_add_right hle v).trans_eq ?_
  unfold v p
  rw [excess_eq ha i y, sub_add_cancel]

end Upper
end Sharp.Windows.Profile
