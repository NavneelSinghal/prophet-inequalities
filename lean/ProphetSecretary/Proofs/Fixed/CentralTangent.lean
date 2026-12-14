module

public import ProphetSecretary.Proofs.Fixed.CentralData
public import ProphetSecretary.Proofs.Fixed.RankTangent
public import ProphetSecretary.Proofs.Fixed.PlanMono
public import ProphetSecretary.Proofs.Fixed.GainPointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The strengthened tangent from fix.tex:1171–1232. Keep the linear
terms in the product for the other pending labels, then average the
resulting sum by the inclusion probabilities. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Central
open Loss Gain
variable {F : Reduction} {ν : Law} {z : ℝ} {i j : ℕ} {S : Finset ℕ}

private def r (x : ℝ) := 2*(exp x-1)/(exp x+1)

private theorem r_deriv (x : ℝ) : HasDerivAt r (1-r x^2/4) x := by
  have hh := Real.hasDerivAt_exp x
  have hp := exp_pos x
  unfold r
  convert (((hh.sub_const 1).const_mul 2).div (hh.add_const 1) (by positivity)) using 1
  field_simp
  ring

private theorem from_zero {f g : Fn} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ≥ 0, 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (show Continuous f from continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
    (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(h t).deriv]; exact hg t (interior_subset ht))
  exact hm (mem_Ici.mpr le_rfl) hx hx

private theorem r_le {x : ℝ} (hx : 0 ≤ x) : r x ≤ x := by
  have hh := from_zero (f := fun t => t-r t)
    (fun t => (hasDerivAt_id' t).sub (r_deriv t))
    (fun t _ => by linarith only [sq_nonneg (r t)]) hx
  simpa [r] using hh

private theorem r_ge {x : ℝ} (hx : 0 ≤ x) : x - x^3/12 ≤ r x := by
  have hh := from_zero (f := fun t => r t - (t-t^3/12))
    (fun t => (r_deriv t).sub ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 12)))
    (fun t ht => by
      have ht' : 0 ≤ r t := div_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (one_le_exp ht))) (by positivity)
      norm_num
      linarith only [pow_le_pow_left₀ ht' (r_le ht) 2]) hx
  simpa [r] using hh

private def η (F : Reduction) (i : ℕ) := F.a*(1-(F.l-F.E.kᵢ i)^2/12)

private theorem other_rate (h : F.base) (hi : i ∈ F.labels) :
    (∑ j ∈ (finite h).toFinset.erase i, F.E.kᵢ j) = F.l-F.E.kᵢ i :=
  eq_sub_of_add_eq ((Finset.sum_erase_add _ _ ((finite h).mem_toFinset.mpr hi)).trans (rate_sum h))

private theorem sigma_ge (h : F.base) (hr : centralRange F.l F.a) (hj : j ∈ F.labels) :
    F.E.kᵢ j / F.a ≤ σ F.a (F.E.kᵢ j) := by
  have ha := a_mem h
  have hk := rate_pos h hj
  have ho : F.E.kᵢ j ≤ odds (F.E.kᵢ j) := by
    unfold odds
    linarith only [add_one_le_exp (F.E.kᵢ j)]
  rw [σ,div_eq_mul_one_div]
  refine mul_le_mul ho (le_min ?_ (le_add_of_nonneg_right (hk.le.trans ho)))
    (div_nonneg zero_le_one ha.1.le) (hk.le.trans ho)
  exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr ha.2) (by linarith only [hr.2.1])

private theorem inclusion_ge (h : F.base) (hr : centralRange F.l F.a)
    (hν : F.referenceLaw ν) (hi : i ∈ F.labels)
    (hj : j ∈ (finite h).toFinset.erase i) :
    η F i * F.E.kᵢ j ≤ F.E.odds j * F.z j := by
  have hj' := (finite h).mem_toFinset.mp (Finset.mem_of_mem_erase hj)
  have hk := rate_pos h hj'
  have ha := a_mem h
  have ho := odds_pos h hj'
  have hk' : F.E.kᵢ j ≤ F.l-F.E.kᵢ i :=
    (Finset.single_le_sum (f := F.E.kᵢ)
      (fun l hl => (rate_pos h ((finite h).mem_toFinset.mp (Finset.mem_of_mem_erase hl))).le)
      hj).trans_eq (other_rate h hi)
  have hz := (Rank.z_range h (Or.inr ⟨ν,hν⟩) (plan_mono h ν hν) hj').1
  calc
    _ ≤ F.a * (F.E.kᵢ j - F.E.kᵢ j^3/12) := by
      unfold η
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha.1.le
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hk' 2) hk.le]
    _ ≤ F.a * r (F.E.kᵢ j) := mul_le_mul_of_nonneg_left (r_ge hk.le) ha.1.le
    _ = F.E.odds j * (F.a/(1+F.E.odds j/2)) := by
      rw [← odds_eq h hj',odds,r]
      rw [show 1+(exp (F.E.kᵢ j)-1)/2 = (exp (F.E.kᵢ j)+1)/2 by ring,div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      have h₀ : 0 < 1+(1-F.a)*F.E.odds j :=
        add_pos zero_lt_one (mul_pos (sub_pos.mpr ha.2) ho)
      refine mul_le_mul_of_nonneg_left (le_trans (div_le_div_of_nonneg_left ha.1.le h₀ ?_) hz) ho.le
      linarith only [mul_le_mul_of_nonneg_right hr.2.1 ho.le]


private theorem gen_lower (h : F.base) (hS : ↑S ⊆ F.labels) {x : ℝ} (hx : 0 ≤ x) :
    1 + (∑ j ∈ S, F.E.odds j)*x ≤ gen F S x := by
  induction S using Finset.induction_on with
  | empty => simp [gen]
  | @insert j S hj ih =>
    have hk := odds_pos h (hS (Finset.mem_insert_self _ _))
    have hs : ↑S ⊆ F.labels := fun _ h' => hS (Finset.mem_insert_of_mem h')
    have hh := mul_le_mul_of_nonneg_left (gen_ge_one h hs hx) (mul_nonneg hk.le hx)
    have hh' := ih hs
    unfold gen at *
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    linarith only [hh,hh']

private theorem duration_lower (h : F.base) (hS : ↑S ⊆ F.labels) :
    1 + (∑ j ∈ S, F.E.odds j)/2 ≤ Gain.duration F S := by
  calc
    _ = ∫ z in (0:ℝ)..1, 1 + (∑ j ∈ S, F.E.odds j)*z := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul,integral_id]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (gen_int F _)
      (fun z hz => gen_lower h hS hz.1)

private theorem add_lower (h : F.base) (hS : ↑S ⊆ F.labels)
    (hi : i ∈ F.labels) (hiS : i ∉ S) :
    F.E.odds i * (1/2 + (∑ j ∈ S, F.E.odds j)/3) ≤
      Gain.duration F (insert i S) - Gain.duration F S := by
  rw [Gain.duration,Gain.duration,← intervalIntegral.integral_sub (gen_int F _) (gen_int F _)]
  calc
    _ = ∫ x in (0:ℝ)..1, F.E.odds i * (x+(∑ j ∈ S, F.E.odds j)*x^2) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),integral_id,
        intervalIntegral.integral_const_mul,integral_pow]
      push_cast
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) ((gen_int F _).sub (gen_int F _))
      intro x hx
      have hh := mul_le_mul_of_nonneg_left (gen_lower h hS hx.1)
        (mul_nonneg (odds_pos h hi).le hx.1)
      unfold gen at *
      rw [Finset.prod_insert hiS]
      linarith only [hh]

private def extra (F : Reduction) (i j : ℕ) := F.e i/2 + F.a/3 + F.e j/2

private theorem b_lower (h : F.base) (hS : ↑S ⊆ F.labels) (hi : i ∈ F.labels)
    (hiS : i ∉ S) (he : ∀ j ∈ F.labels, 0 ≤ F.e j) :
    F.E.odds i*(F.e i+F.a/2 + ∑ j ∈ S, F.E.odds j * extra F i j) ≤
      b F F.a (insert i S) - b F F.a S := by
  have h₁ := mul_le_mul_of_nonneg_left (add_lower h hS hi hiS) (a_mem h).1.le
  have h₂ := mul_le_mul_of_nonneg_left (duration_lower h hS)
    (mul_nonneg (odds_pos h hi).le (he i hi))
  have h₃ : (∑ j ∈ S, F.E.odds j * F.e j) * (F.E.odds i/2) ≤
      (∑ j ∈ S, F.E.odds j * F.e j * Gain.duration F ((insert i S).erase j)) -
        ∑ j ∈ S, F.E.odds j * F.e j * Gain.duration F (S.erase j) := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hij : i ≠ j := by rintro rfl; exact hiS hj
    rw [Finset.erase_insert_of_ne hij,← mul_sub]
    exact mul_le_mul_of_nonneg_left (duration_add h (sub_erase hS j) hi
      (fun hi' => hiS (Finset.mem_of_mem_erase hi')))
      (mul_nonneg (odds_pos h (hS hj)).le (he j (hS hj)))
  have heq : (∑ j ∈ S, F.E.odds j * extra F i j) =
      (∑ j ∈ S, F.E.odds j)*(F.e i/2+F.a/3) + (∑ j ∈ S, F.E.odds j * F.e j)/2 := by
    rw [Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold extra; ring
  unfold b
  rw [Finset.sum_insert hiS,Finset.erase_insert hiS,heq]
  linarith only [h₁,h₂,h₃]


private theorem expect_linear (p f : ℕ → ℝ) (S : Finset ℕ) :
    expect p S (fun A => ∑ j ∈ A, f j) = ∑ j ∈ S, f j * p j := by
  calc
    _ = expect p S (fun A => ∑ j ∈ S, f j * ind (j ∈ A)) := by
      apply Finset.sum_congr rfl
      intro A hA
      have ha := Finset.mem_powerset.mp hA
      have hf : S.filter (· ∈ A) = A := by ext j; simp [and_iff_right_of_imp (show j ∈ A → j ∈ S from fun hh => ha hh)]
      simp only [ind,mul_ite,mul_one,mul_zero,← Finset.sum_filter,hf]
    _ = _ := by
      rw [expect_sum p S S (fun j A => f j * ind (j ∈ A))]
      exact Finset.sum_congr rfl fun j hj => by rw [expect_mul,expect_mem p hj]

private theorem delta_lower (h : F.base) (hr : centralRange F.l F.a) (hν : F.referenceLaw ν)
    (hi : i ∈ F.labels) (he : ∀ j ∈ F.labels, 0 ≤ F.e j) :
    F.e i + F.a/2 + (∑ j ∈ (finite h).toFinset.erase i, η F i * F.E.kᵢ j * extra F i j) ≤
      F.Δ i / F.E.odds i := by
  let S := (finite h).toFinset.erase i
  have hS : ↑S ⊆ F.labels := sub_erase (all_sub h) i
  have hz : ∀ j ∈ S, F.z j ∈ Icc 0 1 := fun j hj =>
    z_all h (Or.inr ⟨ν,hν⟩) (plan_mono h ν hν) j (Finset.mem_of_mem_erase hj)
  have heq : F.Δ i = expect F.z S (fun A => b F F.a (insert i A)-b F F.a A) := marginal_eq h i
  have hh := expect_mono (f := fun A => F.E.odds i*(F.e i+F.a/2 +
      ∑ j ∈ A, F.E.odds j * extra F i j))
    (g := fun A => b F F.a (insert i A)-b F F.a A) hz (fun A hA =>
      b_lower h (fun _ hj => hS (hA hj)) hi (fun hh => Finset.notMem_erase i _ (hA hh)) he)
  rw [expect_mul,expect_add,expect_const,expect_linear F.z (fun j => F.E.odds j * extra F i j),
    ← heq] at hh
  rw [le_div_iff₀ (odds_pos h hi),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (odds_pos h hi).le) hh
  refine Finset.sum_le_sum fun j hj => ?_
  have hpos : 0 ≤ extra F i j := add_nonneg
    (add_nonneg (div_nonneg (he i hi) (by norm_num)) (div_nonneg (a_mem h).1.le (by norm_num)))
    (div_nonneg (he j (hS hj)) (by norm_num))
  rw [mul_right_comm (F.E.odds j)]
  exact mul_le_mul_of_nonneg_right (inclusion_ge h hr hν hi hj) hpos


private theorem other_terms (h : F.base) (hr : centralRange F.l F.a) {H w : ℝ}
    (hc : F.bounded H) (i : ℕ) (hj : j ∈ F.labels) :
    F.E.kᵢ j * (w * η F i * (F.e i + 2*F.a/3) + H * min (w*η F i) (w^2/F.a)) ≤
      2*w * (η F i * F.E.kᵢ j * extra F i j) + w^2 * (σ F.a (F.E.kᵢ j)*(H-F.e j)) := by
  have he := Rank.mean_bounds h hc j hj
  have hm : H*min (w*η F i) (w^2/F.a) ≤ F.e j*(w*η F i)+(H-F.e j)*(w^2/F.a) := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (w*η F i) (w^2/F.a)) he.1
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (w*η F i) (w^2/F.a)) (sub_nonneg.mpr he.2)
    linarith only [h₁,h₂]
  have hσ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sigma_ge h hr hj)
    (sub_nonneg.mpr he.2)) (sq_nonneg w)
  unfold extra
  simp only [div_eq_mul_inv _ F.a] at hm hσ ⊢
  linarith only [hσ,mul_le_mul_of_nonneg_left hm (rate_pos h hj).le]

private theorem tangent_terms (h : F.base) (hr : centralRange F.l F.a) (hν : F.referenceLaw ν)
    {H w : ℝ} (hc : F.bounded H) (hi : i ∈ F.labels) (hw : 0 ≤ w) :
    2*w*(F.e i+F.a/2) - w^2*(Lstar F.l F.a H-σ F.a (F.E.kᵢ i)*(H-F.e i)) +
      (F.l-F.E.kᵢ i)*(w*η F i*(F.e i+2*F.a/3) + H*min (w*η F i) (w^2/F.a)) ≤
    2*w*(F.Δ i / F.E.odds i) - w^2 * F.Lavg H := by
  let S := (finite h).toFinset.erase i
  have hd := mul_le_mul_of_nonneg_left (delta_lower h hr hν hi
    (fun j hj => (Rank.mean_bounds h hc j hj).1)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hw)
  have he : F.Lavg H = Lstar F.l F.a H -
      ((∑ j ∈ S, σ F.a (F.E.kᵢ j)*(H-F.e j)) + σ F.a (F.E.kᵢ i)*(H-F.e i)) := by
    rw [Reduction.Lavg,finite_sum (finite h) (fun j => σ F.a (F.E.kᵢ j)*(H-F.e j))]
    exact congrArg (_ - ·) (Finset.sum_erase_add _ _ ((finite h).mem_toFinset.mpr hi)).symm
  have hs := Finset.sum_le_sum (s := S) (fun j hj => other_terms h hr (w := w) hc i
    ((finite h).mem_toFinset.mp (Finset.mem_of_mem_erase hj)))
  rw [← Finset.sum_mul,other_rate h hi,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum] at hs
  rw [he]
  linarith only [hs,hd]

theorem tangent_lower (h : F.base) (hr : centralRange F.l F.a) (hν : F.referenceLaw ν)
    (hc : F.bounded (cap F.l F.a z)) (t : ℕ → Tangent) (hi : i ∈ F.labels)
    (ht : (t i).valid F.l F.a (F.E.kᵢ i)) :
    F.G * line F z t i (F.e i / F.G) ≤
      (t i).weight * (2*(t i).w*(F.Δ i / F.E.odds i) - (t i).w^2*F.Lavg (cap F.l F.a z)) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tangent_terms h hr hν hc hi ht.1)
    ht.2.1)
  have hG := scale_pos h
  simp only [line,Tangent.line,ite_true,η]
  field_simp
  ring

end Sharp.Fixed.Central

