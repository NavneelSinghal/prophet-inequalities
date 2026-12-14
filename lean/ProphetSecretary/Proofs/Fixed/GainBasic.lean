module

public import ProphetSecretary.Proofs.Fixed.LossSchedule
public import ProphetSecretary.Proofs.Games.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Failure probabilities, the tilted inclusion probabilities of fix.tex:399–463
and positivity of the reduced slope bound in fix.tex:484–505. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

variable {F : Reduction} {i : ℕ}

theorem finite (h : F.base) : F.labels.Finite := h.2.2.1.subset fun _ hi => hi.1

theorem finite_sum {S : Set ℕ} (h : S.Finite) (f : ℕ → ℝ) :
    (∑' i : S, f i) = ∑ i ∈ h.toFinset, f i := by
  rw [tsum_subtype S f, tsum_eq_sum (s := h.toFinset) (by
    intro i hi
    exact Set.indicator_of_notMem (fun his => hi (h.mem_toFinset.mpr his)) f)]
  exact Finset.sum_congr rfl fun _ hi => Set.indicator_of_mem (h.mem_toFinset.mp hi) _

theorem q_prod (h : F.base) :
    F.E.q = ∏ i ∈ (finite h).toFinset, (1-F.E.pᵢ i) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have : IsFiniteMeasure F.E.G.ν := by rw [h.2.1]; infer_instance
  rw [Normal.q_eq hB, h.2.1, ← finite_label_prod (finite h)]
  simp [labels]

theorem q_pos (h : F.base) : 0 < F.E.q := by
  rw [q_prod h]
  exact Finset.prod_pos fun i hi => sub_pos.mpr (success_mem h ((finite h).mem_toFinset.mp hi)).2

theorem l_pos (h : F.base) : 0 < F.l :=
  lt_of_lt_of_le (by norm_num) h.2.2.2.2.2.2.1.1

theorem a_mem (h : F.base) : F.a ∈ Ioo (0:ℝ) 1 := h.2.2.2.2.2.2.2.1

theorem odds_pos (h : F.base) (hi : i ∈ F.labels) : 0 < F.E.odds i :=
  div_pos (success_mem h hi).1 (sub_pos.mpr (success_mem h hi).2)

theorem odds_eq (h : F.base) (hi : i ∈ F.labels) : odds (F.E.kᵢ i) = F.E.odds i := by
  have hp := sub_pos.mpr (success_mem h hi).2
  unfold odds Normal.kᵢ Normal.odds
  rw [Real.exp_neg, Real.exp_log hp]
  field_simp
  ring

theorem odds_prod (h : F.base) :
    (∏ i ∈ (finite h).toFinset, (1+F.E.odds i)) = exp F.l := by
  have he : exp F.l = F.E.q⁻¹ := by
    unfold Reduction.l Normal.rate
    rw [Real.exp_neg, Real.exp_log (q_pos h)]
  rw [he, q_prod h, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hp := sub_pos.mpr (success_mem h ((finite h).mem_toFinset.mp hi)).2
  unfold Normal.odds
  field_simp
  ring

private theorem sum_bound (A : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ A, 0 ≤ f i) :
    1 + ∑ i ∈ A, f i ≤ ∏ i ∈ A, (1+f i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have h₀ : 0 ≤ f i := hf _ (Finset.mem_insert_self _ _)
    have h₁ : ∀ j ∈ A, 0 ≤ f j := fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h₂ := mul_le_mul_of_nonneg_left (ih h₁) (by positivity : 0 ≤ 1+f i)
    linarith only [h₂, mul_nonneg h₀ (Finset.sum_nonneg h₁)]

theorem odds_sum (h : F.base) : (∑ i ∈ (finite h).toFinset, F.E.odds i) ≤ odds F.l := by
  have hp := sum_bound (finite h).toFinset F.E.odds
    (fun i hi => (odds_pos h ((finite h).mem_toFinset.mp hi)).le)
  rw [odds_prod h] at hp
  unfold odds
  linarith

theorem Lavg_ge_one (h : F.base) {H : ℝ} (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) :
    1 ≤ F.Lavg H := by
  have hH : 0 ≤ H := by
    by_contra! hneg
    have hempty : (finite h).toFinset = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        hneg.not_ge ((he i ((finite h).mem_toFinset.mp hi)).1.trans
          (he i ((finite h).mem_toFinset.mp hi)).2)
    have hq := q_prod h
    rw [hempty, Finset.prod_empty] at hq
    have hp := l_pos h
    simp [Reduction.l, Normal.rate, hq] at hp
  have hα := sub_pos.mpr (a_mem h).2
  have hs : (∑ i ∈ (finite h).toFinset, σ F.a (F.E.kᵢ i)*(H-F.e i)) ≤
      (1/2+H)*odds F.l/(1-F.a) := by
    calc
      _ ≤ ∑ i ∈ (finite h).toFinset, (1/2+H)*F.E.odds i/(1-F.a) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (finite h).mem_toFinset.mp hi
        have hK := odds_pos h hi'
        have hσ : σ F.a (F.E.kᵢ i) ≤ F.E.odds i*(1/(1-F.a)) := by
          unfold σ
          rw [odds_eq h hi']
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le
        have he' := he i hi'
        apply le_trans (mul_le_mul hσ (show H-F.e i ≤ 1/2+H by linarith [he'.1])
          (sub_nonneg.mpr he'.2) (by positivity))
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (odds_sum h) (by positivity)) hα.le
  unfold Lavg
  rw [finite_sum (finite h) (fun i => σ F.a (F.E.kᵢ i)*(H-F.e i)), le_sub_iff_add_le]
  exact (add_le_add_right hs 1).trans (le_max_left _ _)

theorem z_mem (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    F.z i ∈ Ioo 0 1 := by
  obtain ⟨w, hw, hwe⟩ := hr
  have ha := a_mem h
  have hp := success_mem h hi
  have hi' : ‖∫ s in F.a..1, F.tail i (F.d+F.G*F.plan.U s)‖ ≤ F.E.pᵢ i * |1-F.a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le ha.2.le] at hs
    have h₀ := (hwe 0 (1-s) ⟨by linarith [hs.2], by linarith [hs.1,ha.1]⟩).2
    unfold Reduction.threshold Schedule.W at h₀
    rw [ite_eq_left (by linarith [hs.1,ha.1] : 1-s < 1-0), sub_sub_cancel] at h₀
    have hT := tail_mem h hi h₀
    rw [Real.norm_eq_abs, abs_of_nonneg hT.1]
    exact hT.2
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha.2)] at hi'
  have hu := (le_abs_self _).trans hi'
  have hden := sub_pos.mpr hp.2
  unfold Reduction.z
  dsimp only
  constructor
  · exact div_pos (mul_pos ha.1 hden) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith only [hu, mul_pos (sub_pos.mpr ha.2) hden]

end Sharp.Fixed.Gain
