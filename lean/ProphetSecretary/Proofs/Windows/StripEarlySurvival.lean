module

public import ProphetSecretary.Proofs.Windows.Profile
import Mathlib.Tactic.Linarith

/-! Initial survival bound, win-num.tex 218–238. The distinguished offer
forces each ordinary offer of value zero to have zero duration. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.Windows.Strip.Early
open Profile Length Percentile

variable {n : ℕ} {A : System n} {D i : Fin n} {d q β s t r : ℝ}

theorem ordinary_sum (ha : A.hypotheses D d q β) :
    ∑ i ∈ Finset.univ.erase D, (A.X i).real (Ioi 0) ≤ -log q := by
  have he := ha.2.2.2.2.2.2.1
  have hp (i) (hi : i ∈ Finset.univ.erase D) : 0 < (A.X i).real {0} := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro h
    exact ha.2.2.1.1.ne (he.trans (Finset.prod_eq_zero hi h.symm)).symm
  rw [he,log_prod (fun i hi => (hp i hi).ne'),← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have : IsProbabilityMeasure (A.X i) := (ha.1.2.1 i).1
  have hsub : Ioi (0:ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => (ne_of_gt hx)
  refine (measureReal_mono (μ := A.X i) hsub).trans ?_
  rw [measureReal_compl (measurableSet_singleton _)]
  rw [measureReal_def,measure_univ,ENNReal.toReal_one]
  linarith only [log_le_sub_one_of_pos (hp i hi)]

theorem density_le (ha : A.hypotheses D d q β) (hi : i ≠ D) (hs : 0 ≤ s) :
    density A i s ≤ (A.X i).real (Ioi 0) := by
  have : IsProbabilityMeasure (A.X i) := (ha.1.2.1 i).1
  have he : uniform.real (quantile (A.X i) ⁻¹' Ioi 0) = (A.X i).real (Ioi 0) := by
    rw [← map_measureReal_apply measurable_quantile measurableSet_Ioi,
      map_quantile (ha.1.2.1 i).2.1]
  rw [← he]
  refine measureReal_mono ?_
  intro u hu
  change s < A.length i (A.Q i u) at hu
  change 0 < quantile (A.X i) u
  by_contra! h
  have hh : A.Q i u = 0 := by
    unfold System.Q
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm,Finset.mem_univ _⟩) ?_
    let F := if D < i then Iio (quantile (A.X i) u) else Iic (quantile (A.X i) u)
    have hz : A.X D F = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ha.2.2.2.2.1] with x hx
      have hh := h.trans_lt (ha.2.1.trans_le hx)
      unfold F
      split
      · exact fun h' => hh.not_ge (le_of_lt h')
      exact fun h' => hh.not_ge h'
    change (A.X D F).toReal = 0
    rw [hz,ENNReal.toReal_zero]
  rw [hh,(ha.1.2.2.2.1 i).2.2.1] at hu
  exact hs.not_gt hu

theorem density_sum (ha : A.hypotheses D d q β) (hr : -log q ≤ r) (hs : 0 ≤ s) :
    ∑ i, density A i s ≤ 1+r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ D)]
  refine add_le_add (density_unit A D s).2 (le_trans ?_ ((ordinary_sum ha).trans hr))
  exact Finset.sum_le_sum fun i hi => density_le ha (Finset.mem_erase.mp hi).1 hs

private theorem linear_terms (f : Fin n → ℝ) (hf : ∀ i, 1 ≤ f i) (T : Finset (Fin n)) :
    1 + ∑ i ∈ T, (f i-1) ≤ ∏ i ∈ T, f i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hn : 0 ≤ ∑ j ∈ T, (f j-1) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hf j)
    linarith only [mul_nonneg (sub_nonneg.mpr (hf i)) hn,
      mul_le_mul_of_nonneg_left ih (zero_le_one.trans (hf i))]

theorem slope (ha : A.hypotheses D d q β) (hr : -log q ≤ r) (hs : 0 ≤ s) :
    ∑ i, A.others i s * density A i s ≤ 1+r*A.S s := by
  have hp := Spos ha.1 hs
  have hu (i : Fin n) : 1 ≤ (A.B i s)⁻¹ :=
    (one_le_inv₀ (Bpos ha.1 i hs)).mpr (B_le_one _ i s)
  have he := linear_terms _ hu Finset.univ
  rw [Finset.prod_inv_distrib] at he
  change 1 + ∑ i, ((A.B i s)⁻¹ - 1) ≤ (A.S s)⁻¹ at he
  have hb (i : Fin n) : A.others i s * density A i s ≤
      A.S s * (density A i s + ((A.B i s)⁻¹ - 1)) := by
    have h₁ : A.S s * (A.B i s)⁻¹ = A.others i s := by
      rw [System.S,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_assoc,
        mul_inv_cancel₀ (Bpos ha.1 i hs).ne',mul_one]
      rfl
    rw [← h₁,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [mul_nonneg (sub_nonneg.mpr (hu i))
      (sub_nonneg.mpr (density_unit A i s).2)]
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have h₁ := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_inv_cancel₀ hp.ne'] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left (density_sum ha hr hs) hp.le]

theorem survival (ha : A.hypotheses D d q β) (hr : -log q ≤ r) (hs : 0 ≤ s) (hst : s ≤ t) :
    A.S t - A.S s ≤ ∫ u in s..t, 1+r*A.S u := by
  have h := (regular ha.1).bound
  have hi (i : Fin n) (x y : ℝ) :
      IntervalIntegrable (fun u => A.others i u * density A i u) volume x y :=
    (density_int A i x y).continuousOn_mul (h.others_cont i).continuousOn
  have he : A.S t - A.S s = ∑ i, ∫ u in s..t, A.others i u * density A i u := by
    rw [show A.S t - A.S s = (1-A.S s)-(1-A.S t) by ring,
      h.product_identity s,h.product_identity t,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
      (hi i s t) (hi i t _)).symm
  rw [he,← intervalIntegral.integral_finsetSum (fun i _ => hi i s t)]
  exact intervalIntegral.integral_mono_on hst
    (by
      convert IntervalIntegrable.sum Finset.univ (fun i _ => hi i s t) using 1
      ext u
      simp only [Finset.sum_apply])
    ((continuous_const.add (continuous_const.mul (S_cont ha.1))).intervalIntegrable _ _)
    fun u hu => slope ha hr (hs.trans hu.1)

end Sharp.Windows.Strip.Early
