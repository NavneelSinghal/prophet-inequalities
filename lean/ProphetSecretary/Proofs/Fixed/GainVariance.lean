module

public import ProphetSecretary.Proofs.Fixed.GainMarginal
public import ProphetSecretary.Proofs.Fixed.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional means and the variance inequality in fix.tex:641–655.
We compute the projection onto the centered indicators under the finite
product law directly. Subtracting d instead of the mean has no effect
on the projection, so the resulting bound uses the second moment at d. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

def expect (p : ℕ → ℝ) (S : Finset ℕ) (f : Finset ℕ → ℝ) :=
  ∑ A ∈ S.powerset, weight p S A*f A

variable {S A : Finset ℕ} {i : ℕ} (p : ℕ → ℝ) (f : Finset ℕ → ℝ)

theorem weight_off (h : i ∉ S) (hA : A ⊆ S) :
    weight p (insert i S) A = (1-p i)*weight p S A := by
  have ha : i ∉ A := fun hi => h (hA hi)
  have he : insert i S \ A = insert i (S \ A) := by
    ext j
    by_cases hj : j = i <;> simp [hj, ha]
  unfold weight
  rw [he, Finset.prod_insert (by simp [h])]
  ring

theorem weight_on (h : i ∉ S) (hA : A ⊆ S) :
    weight p (insert i S) (insert i A) = p i*weight p S A := by
  have ha : i ∉ A := fun hi => h (hA hi)
  have he : insert i S \ insert i A = S \ A := by
    ext j
    by_cases hj : j = i <;> simp [hj, h]
  unfold weight
  rw [he, Finset.prod_insert ha]
  ring

theorem split_expect (h : i ∉ S) :
    expect p (insert i S) f =
      (1-p i)*expect p S f + p i*expect p S (fun A => f (insert i A)) := by
  unfold expect
  rw [Finset.sum_powerset_insert h, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun A hA => by
      rw [weight_off p h (Finset.mem_powerset.mp hA), mul_assoc]
  · exact Finset.sum_congr rfl fun A hA => by
      rw [weight_on p h (Finset.mem_powerset.mp hA), mul_assoc]

def center (i : ℕ) (A : Finset ℕ) : ℝ := (if i ∈ A then 1 else 0)-p i

theorem covariance (hi : i ∈ S) :
    expect p S (fun A => center p i A * f A) =
      p i * (1-p i) * marginal p (S.erase i) i f := by
  have hh := split_expect p (fun A => center p i A*f A) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at hh
  rw [hh]
  unfold expect marginal
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have ha : i ∉ A := fun hi => Finset.notMem_erase i S (Finset.mem_powerset.mp hA hi)
  simp only [center, ha, Finset.mem_insert_self, ite_false, ite_true]
  ring

def proj (S : Finset ℕ) (D : ℕ → ℝ) (A : Finset ℕ) :=
  ∑ j ∈ S, D j * center p j A

theorem proj_marginal (D : ℕ → ℝ) (hi : i ∈ S) :
    marginal p (S.erase i) i (proj p S D) = D i := by
  calc
    _ = ∑ A ∈ (S.erase i).powerset, weight p (S.erase i) A * D i := by
      apply Finset.sum_congr rfl
      intro A hA
      have ha : i ∉ A := fun hi => Finset.notMem_erase i S (Finset.mem_powerset.mp hA hi)
      congr 1
      unfold proj
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi]
      · simp [center, ha]
        ring
      · intro j _ hj
        simp [center, hj]
    _ = _ := by rw [← Finset.sum_mul, total_weight, one_mul]

theorem proj_expect {D : ℕ → ℝ} (hd : ∀ i ∈ S, marginal p (S.erase i) i f = D i) :
    expect p S (fun A => proj p S D A * f A) = ∑ i ∈ S, p i*(1-p i)*D i^2 := by
  unfold expect proj
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = D i * expect p S (fun A => center p i A * f A) := by
      unfold expect
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [covariance p f hi, hd i hi]; ring

theorem variance_bound (d : ℝ) {D : ℕ → ℝ} (hp : ∀ i ∈ S, p i ∈ Icc 0 1)
    (hd : ∀ i ∈ S, marginal p (S.erase i) i f = D i) :
    (∑ i ∈ S, p i*(1-p i)*D i^2) ≤ expect p S (fun A => (f A - d)^2) := by
  have hx : ∀ i ∈ S, marginal p (S.erase i) i (fun A => f A-d) = D i := by
    intro i hi
    rw [← hd i hi]
    simp [marginal]
  have hy : ∀ i ∈ S, marginal p (S.erase i) i (proj p S D) = D i :=
    fun _ hi => proj_marginal p D hi
  have hh : 2*expect p S (fun A => proj p S D A * (f A-d)) -
      expect p S (fun A => proj p S D A * proj p S D A) ≤
      expect p S (fun A => (f A - d)^2) := by
    unfold expect
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro A hA
    linarith only [mul_nonneg (weight_nonneg hp (Finset.mem_powerset.mp hA))
      (sq_nonneg (f A-d-proj p S D A))]
  rw [proj_expect p _ hx, proj_expect p _ hy, two_mul, add_sub_cancel_right] at hh
  exact hh

/-- After bounding both slopes by Lavg, fix.tex:641–655. -/
theorem of_triangle_bound (F : Reduction) (h : F.base) (hp : F.standard)
    (H : ℝ) (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H)
    (ht : F.E.q / (2*F.Lavg H) * expect F.z (finite h).toFinset
      (fun A => (b F F.a A-F.d)^2) ≤ F.gain) :
    0 < F.Lavg H ∧
    F.E.q / (2*F.Lavg H) * (∑' i : F.labels, F.z i * (1-F.z i) * F.Δ i ^ 2) ≤ F.gain ∧
    ∀ i ∈ F.labels, F.E.odds i * (F.e i + F.a/2) ≤ F.Δ i := by
  have hr := regular (fun _ hG hν _ S _ =>
    (Game.continuous_price hG hν S).mono Ioc_subset_Icc_self) h hp
  have hL := zero_lt_one.trans_le (Lavg_ge_one h he)
  refine ⟨hL, ?_, fun _ hi => delta_lower h hr (fun j hj => (he j hj).1) hi⟩
  rw [finite_sum (finite h) (fun i => F.z i * (1-F.z i) * F.Δ i ^ 2)]
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (q_pos h).le (by positivity))
  exact variance_bound _ _ _
    (fun _ hi => Ioo_subset_Icc_self (z_mem h hr ((finite h).mem_toFinset.mp hi)))
    (fun i _ => (marginal_eq h i).symm)

end Sharp.Fixed.Gain
