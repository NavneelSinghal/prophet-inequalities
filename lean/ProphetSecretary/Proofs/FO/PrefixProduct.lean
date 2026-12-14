module

public import ProphetSecretary.Proofs.FO.ArrivalWinning
public import ProphetSecretary.Proofs.FO.RootAnalysis

/-!
The small-speed product estimate and the pointwise comparison of slopes
in free-order.tex:839–886. Taylor's inequality for exp through degree three,
multiplied by 1−w, gives the polynomial used there.
-/
@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace Sharp.FO.Loss
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}

lemma q_pos (hX : Regular X) (ha : Speeds a) : 0 < q a := by
  let : Nonempty (Fin n) := ⟨⟨0, by have := hX.1; omega⟩⟩
  exact Finset.sum_pos (fun i _ => pow_pos (ha.1 i) 2) Finset.univ_nonempty

lemma speed_bound (hq : q a ≤ 0.01) (i : Fin n) : a i ≤ 0.1 := by
  have h : (a i)^2 ≤ q a := Finset.single_le_sum (f := fun i => (a i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  nlinarith

def term (w : ℝ) := max (1-w) 0 * exp w
def factor (u : ℝ) := 1/2+u/3+u^2/6

lemma term_mem (w : ℝ) : term w ∈ Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (le_max_right _ _) (exp_pos w).le, ?_⟩
  rw [term, ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
  exact max_le (by linarith [add_one_le_exp (-w)]) (exp_pos _).le

lemma term_est {w z : ℝ} (hw : 0 ≤ w) (hz : w ≤ 0.1*z) :
    1-term w ≤ w^2 * factor (min (0.1*z) 1) := by
  rcases le_total w 1 with h | h
  · have hw' := le_min hz h
    have H := Real.sum_le_exp_of_nonneg hw 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at H
    rw [term, max_eq_left (sub_nonneg.mpr h)]
    apply le_trans (b := w^2 * factor w)
    · unfold factor
      linarith [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h)]
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold factor
      linarith [pow_le_pow_left₀ hw hw' 2]
  · rw [term, max_eq_right (sub_nonpos.mpr h), zero_mul, sub_zero, min_eq_right (h.trans hz)]
    norm_num [factor]
    rwa [abs_of_nonneg hw]

lemma prod_est (s : Finset (Fin n)) (v : Fin n → ℝ) :
    1 - ∏ i ∈ s, term (v i) ≤ ∑ i ∈ s, (1-term (v i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h : ∏ j ∈ s, term (v j) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (term_mem _).1) (fun _ _ => (term_mem _).2)
    linarith [mul_nonneg (sub_nonneg.mpr (term_mem (v i)).2) (sub_nonneg.mpr h)]

lemma product_bound (hX : Regular X) (ha : Speeds a) (hq : q a ≤ 0.01)
    {z : ℝ} (hz : 0 < z) :
    curve X a z - (1-exp (-z)) ≤ exp (-z)*q a*z^2*factor (min (0.1*z) 1) := by
  let v := fun i => a i*z
  have hb : ∀ i, 0 ≤ v i := fun i => (mul_pos (ha.1 i) hz).le
  have h := Arrival.border hX v hb
  have he : ∏ i, term (v i) = (∏ i, max (1-v i) 0) * exp z := by
    simp only [term, Finset.prod_mul_distrib, ← Real.exp_sum, v, ← Finset.sum_mul, ha.2, one_mul]
  have h' := (prod_est Finset.univ v).trans (Finset.sum_le_sum (fun i _ =>
    term_est (hb i) (mul_le_mul_of_nonneg_right (speed_bound hq i) hz.le)))
  rw [he] at h'
  simp only [v, mul_pow, ← Finset.sum_mul] at h'
  have ht := mul_le_mul_of_nonneg_left h' (exp_pos (-z)).le
  have e : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  unfold curve q
  unfold v at h
  linarith [congrArg (fun t => (∏ i, max (1-a i*z) 0) * t) e]

lemma nonneg_loss (r z : ℝ) : 0 ≤ exp (-z)+(z-1-r)*exp (-r) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (r-z)) (exp_pos (-r)).le
  rw [← exp_add, show r-z + -r = -z by ring] at h
  linarith

lemma trial (hX : Regular X) (ha : Speeds a) (hq : q a ≤ 0.01)
    {r z : ℝ} (hz : 0 < z) :
    (curve X a z - t₀ r)/z ≤ exp (-r) + q a * cellExpr r z := by
  have h := product_bound hX ha hq hz
  have h' := mul_le_mul_of_nonneg_right
    (show 100 * q a ≤ 1 by linarith) (nonneg_loss r z)
  unfold t₀ cellExpr
  dsimp only
  unfold factor at h
  field_simp
  rw [mul_comm z (0.1:ℝ)]
  linarith

end Sharp.FO.Loss
