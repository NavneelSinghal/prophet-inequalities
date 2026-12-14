module

public import ProphetSecretary.Proofs.IID.Prizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace Sharp.IID.Finite

/-- At fixed rate, the loss from the finite approximation tends to zero. -/
theorem comparison_factor_tendsto (I : Ranked) :
    Tendsto (fun n : ℕ => (n:ℝ)/(n+1) * f (I.rate/(n+1))^2) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/(n+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hd.const_div_atTop 1)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    field_simp
    ring
  have hf : Tendsto (fun n : ℕ => f (I.rate/(n+1))) atTop (𝓝 1) := by
    have he := (hd.const_div_atTop I.rate).neg.rexp
    rw [neg_zero, exp_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
    · intro n
      let z := I.rate/((n:ℝ)+1)
      have hz : 0 < z := div_pos I.hr (by positivity)
      change exp (-z) ≤ f z
      rw [f, ite_eq_right hz.ne', le_div_iff₀ hz]
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp z) (exp_pos (-z)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h
      linarith
    · intro n
      let z := I.rate/((n:ℝ)+1)
      have hz : 0 < z := div_pos I.hr (by positivity)
      change f z ≤ 1
      rw [f, ite_eq_right hz.ne', div_le_iff₀ hz]
      linarith [add_one_le_exp (-z)]
  simpa only [one_pow, one_mul] using ht.mul (hf.pow 2)

/-- The finite and Poisson infima agree, and the finite constants converge. -/
theorem equivalent_of_comparisons (hred : CP = infRates univ)
    (hforward : ∀ n : ℕ, 2 ≤ n → CP ≤ cn n)
    (hreverse : ∀ (I : Ranked) (n : ℕ), 1 ≤ n →
      (n:ℝ)/(n+1) * f (I.rate/(n+1))^2 * cn n ≤ I.ratio) :
    Tendsto cn atTop (𝓝 CP) ∧ C = CP := by
  have lowerBound : ∀ n : ℕ, 1 ≤ n → CP ≤ cn n := by
    intro n hn
    rcases hn.eq_or_lt with rfl | hn
    · exact (hforward 2 le_rfl).trans (upper_two.trans lower_one)
    · exact hforward n hn
  have hlim : Tendsto cn atTop (𝓝 CP) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact ha.trans_le (lowerBound n hn)
    · have hne : {z : ℝ | ∃ I : Ranked, I.rate ∈ (univ : Set ℝ) ∧ z = I.ratio}.Nonempty := by
        let I : Ranked := ⟨0, 1, fun _ => 1, le_rfl, zero_lt_one, measurable_const,
          fun _ _ _ _ _ => le_rfl, ae_of_all _ (fun _ => zero_lt_one),
          integrableOn_const (by simp [Real.volume_Ioo])⟩
        exact ⟨I.ratio, I, mem_univ _, rfl⟩
      rw [hred, infRates] at hb
      obtain ⟨_, ⟨I, _, rfl⟩, hI⟩ := exists_lt_of_csInf_lt hne hb
      have h := (comparison_factor_tendsto I).mul (tendsto_const_nhds (x := b))
      rw [one_mul] at h
      filter_upwards [eventually_ge_atTop 1, h.eventually (lt_mem_nhds hI)] with n hn he
      exact lt_of_mul_lt_mul_left ((hreverse I n hn).trans_lt he) (by positivity)
  refine ⟨hlim, le_antisymm (ge_of_tendsto hlim ?_) ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply csInf_le _ (show cn n ∈ {z : ℝ | ∃ k : ℕ, 0 < k ∧ z = cn k} from ⟨n, hn, rfl⟩)
    exact ⟨0, by rintro _ ⟨k, _, rfl⟩; exact cn_nonneg k⟩
  · unfold C
    refine le_csInf ⟨cn 1, 1, Nat.one_pos, rfl⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    exact lowerBound n hn

end Sharp.IID.Finite
