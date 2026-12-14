module

public import ProphetSecretary.Proofs.Fixed.GainChord
public import ProphetSecretary.Proofs.Fixed.GainTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The individual tangent contributions in fix.tex:600–618, including
the reductions for label-specific mean excesses. The estimates hold
for every subset of the other indicators. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

variable {F : Reduction} {A S : Finset ℕ} {i : ℕ} {H : ℝ}

theorem gen_erase (h : F.base) (hi : i ∈ F.labels) :
    gen F ((finite h).toFinset.erase i) 1 * F.E.odds i = exp F.l * F.E.pᵢ i := by
  let S := (finite h).toFinset
  have hm := Finset.prod_erase_mul S (fun j => 1+F.E.odds j*1)
    ((finite h).mem_toFinset.mpr hi)
  rw [← gen_all h]
  change gen F (S.erase i) 1 * (1+F.E.odds i*1) = gen F S 1 at hm
  rw [← hm, mul_assoc]
  congr 1
  have hp := sub_pos.mpr (success_mem h hi).2
  unfold Normal.odds
  field_simp
  ring

theorem gen_others (h : F.base) (hA : ↑A ⊆ F.labels) (hi : i ∈ F.labels) (hiA : i ∉ A)
    {z : ℝ} (hz : z ∈ Icc 0 1) :
    F.E.odds i * gen F A z ≤ exp F.l * F.E.pᵢ i := by
  have hs : A ⊆ (finite h).toFinset.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hiA hj, sub_all h hA hj⟩
  rw [← gen_erase h hi, mul_comm _ (F.E.odds i)]
  exact mul_le_mul_of_nonneg_left (gen_mono h (sub_erase (all_sub h) i) hs hz.1 hz.2)
    (odds_pos h hi).le

theorem running_change (h : F.base) (hA : ↑A ⊆ F.labels) (hi : i ∈ F.labels) (hiA : i ∉ A) :
    duration F (insert i A) - duration F A ≤ exp F.l * F.E.pᵢ i / 2 := by
  unfold duration
  rw [← intervalIntegral.integral_sub (gen_int F _) (gen_int F _)]
  calc
    _ ≤ ∫ z in (0:ℝ)..1, exp F.l * F.E.pᵢ i * z := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((gen_int F _).sub (gen_int F _)) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro z hz
      have hh := mul_le_mul_of_nonneg_right (gen_others h hA hi hiA hz) hz.1
      unfold gen at *
      rw [Finset.prod_insert hiA]
      linarith only [hh]
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem duration_mono (h : F.base) (hS : ↑S ⊆ F.labels) (hA : A ⊆ S) :
    duration F A ≤ duration F S :=
  intervalIntegral.integral_mono_on zero_le_one (gen_int F _) (gen_int F _)
    (fun _ hz => gen_mono h hS hA hz.1 le_rfl)

theorem discount_change (h : F.base) (hA : ↑A ⊆ F.labels) (hi : i ∈ F.labels)
    (hiA : i ∉ A) (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) :
    F.E.odds i*(H-F.e i) ≤ discount F H (insert i A) - discount F H A := by
  have hiA' : ↑(insert i A) ⊆ F.labels := by simpa using
    (Set.insert_subset hi hA : insert i (↑A : Set ℕ) ⊆ F.labels)
  unfold discount
  rw [Finset.sum_insert hiA, Finset.erase_insert hiA, le_sub_iff_add_le]
  apply add_le_add (le_mul_of_one_le_right
    (mul_nonneg (odds_pos h hi).le (sub_nonneg.mpr (he i hi).2)) (duration_ge_one h hA))
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (duration_mono h (sub_erase hiA' j)
    (Finset.erase_subset_erase j (Finset.subset_insert i A)))
    (mul_nonneg (odds_pos h (hA hj)).le (sub_nonneg.mpr (he j (hA hj)).2))

def changeBound (F : Reduction) (H : ℝ) (i : ℕ) :=
  (F.a/2+H)*exp F.l*F.E.pᵢ i - F.E.odds i*(H-F.e i)

theorem b_change (h : F.base) (hA : ↑A ⊆ F.labels) (hi : i ∈ F.labels)
    (hiA : i ∉ A) (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) :
    b F F.a (insert i A) - b F F.a A ≤ changeBound F H i := by
  have hD := mul_le_mul_of_nonneg_left (running_change h hA hi hiA) (a_mem h).1.le
  have hP := mul_le_mul_of_nonneg_left (gen_others h hA hi hiA ⟨zero_le_one,le_rfl⟩)
    ((he i hi).1.trans (he i hi).2)
  have hR := discount_change h hA hi hiA he
  rw [uniform_excess F H _ (insert i A), uniform_excess F H _ A]
  unfold changeBound gen at *
  rw [Finset.prod_insert hiA]
  linarith only [hD,hP,hR]

theorem changeBound_nonneg (h : F.base) (hi : i ∈ F.labels)
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) : 0 ≤ changeBound F H i := by
  have hA : ↑(∅ : Finset ℕ) ⊆ F.labels := by simp
  have hn := Finset.notMem_empty i
  exact le_trans (mul_nonneg (odds_pos h hi).le
    (add_nonneg (he i hi).1 (half_pos (a_mem h).1).le))
    ((b_add h hA hi hn (fun j hj => (he j hj).1) (a_mem h).1.le).trans (b_change h hA hi hn he))

theorem tangent_bound (h : F.base) (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hH : 0 ≤ H) :
    1+odds F.l/2 + (∑ i ∈ (finite h).toFinset, (1/F.a+F.E.odds i)*changeBound F H i)
      ≤ F.Lavg H := by
  have hα := (a_mem h).1
  have hr : (∑ i ∈ (finite h).toFinset, σ F.a (F.E.kᵢ i)*(H-F.e i)) ≤
      ∑ i ∈ (finite h).toFinset, (1/F.a+F.E.odds i)*(F.E.odds i*(H-F.e i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := (finite h).mem_toFinset.mp hi
    unfold σ
    rw [odds_eq h hi']
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (odds_pos h hi').le)
      (sub_nonneg.mpr (he i hi').2)).trans_eq (by ring)
  have hT := mul_le_mul_of_nonneg_left (tangent_sum h)
    (add_nonneg (half_pos hα).le hH)
  have hL := (add_le_add_right hT (1+odds F.l/2)).trans
    (show _ ≤ Lstar F.l F.a H from le_max_right _ _)
  have hid : (∑ i ∈ (finite h).toFinset, (1/F.a+F.E.odds i)*changeBound F H i) =
      (F.a/2+H)*(exp F.l * ∑ i ∈ (finite h).toFinset, (1/F.a+F.E.odds i)*F.E.pᵢ i) -
      ∑ i ∈ (finite h).toFinset, (1/F.a+F.E.odds i)*(F.E.odds i*(H-F.e i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold changeBound; ring
  unfold Lavg
  rw [finite_sum (finite h) (fun i => σ F.a (F.E.kᵢ i)*(H-F.e i)), hid]
  linarith only [hr,hL]

end Sharp.Fixed.Gain
