module

public import ProphetSecretary.Proofs.FO.PrefixProduct

/-!
Comparison of trial slopes and column maxima, free-order.tex:796–808 and
877–897. When T(y) ≥ t, the tangent at y bounds every trial slope beyond y
by the slope at y. This is the restriction on the optimizer used in the paper.
-/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Loss
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}

lemma tangent (hX : Regular X) (ha : Speeds a) {w y t : ℝ} (hy : 0 < y)
    (hw : y ≤ w) (ht : t ≤ T X a y) :
    (curve X a w - t)/w ≤ (curve X a y - t)/y := by
  let L := ∑ i, a i * πwin X i (a i*y)
  have he : T X a y = curve X a y - y*L := by
    unfold T curve L
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc : curve X a w - curve X a y ≤ (w-y)*L := by
    unfold curve L
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := Arrival.pi_cont hX i
    have hu := mul_le_mul_of_nonneg_left hw (ha.1 i).le
    rw [Cᵢ, Cᵢ, intervalIntegral.integral_interval_sub_left
      (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
    apply le_trans (intervalIntegral.integral_mono_on hu (hi.intervalIntegrable _ _)
      intervalIntegrable_const (fun x hx => Arrival.pi_anti hX i hx.1))
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  rw [he] at ht
  rw [div_le_div_iff₀ (hy.trans_le hw) hy]
  linarith [mul_le_mul_of_nonneg_right hc hy.le, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hw)]

lemma curve_le (hX : Regular X) (ha : Speeds a) {x : ℝ} (hx : 0 ≤ x) :
    curve X a x ≤ x := by
  apply le_trans (b := ∑ i, a i*x)
  · apply Finset.sum_le_sum
    intro i _
    have hu := mul_nonneg (ha.1 i).le hx
    apply le_trans (intervalIntegral.integral_mono_on hu
      ((Arrival.pi_cont hX i).intervalIntegrable _ _) intervalIntegrable_const
      (fun p _ => (Arrival.pi_mem hX i p).2))
    simp
  · rw [← Finset.sum_mul, ha.2, one_mul]

lemma T_le (hX : Regular X) (ha : Speeds a) {x : ℝ} (hx : 0 ≤ x) : T X a x ≤ x :=
  le_trans (Finset.sum_le_sum fun i _ => sub_le_self _ (mul_nonneg
    (mul_nonneg (ha.1 i).le hx) (Arrival.pi_mem hX i _).1)) (curve_le hX ha hx)

lemma dual_bdd {F : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → F x ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (range fun z : Ioi (0:ℝ) => (F z - t)/z.val) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z,rfl⟩
  rw [div_le_one z.property]
  exact (sub_le_self _ ht).trans (h z z.property)

lemma dual_anti {F : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → F x ≤ x) :
    AntitoneOn (dual F) (Icc 0 1) := by
  intro t ht u _ htu
  apply ciSup_le
  intro z
  exact le_trans (div_le_div_of_nonneg_right (sub_le_sub_left htu _)
    (le_of_lt (mem_Ioi.mp z.property))) (le_ciSup (dual_bdd h ht.1) z)

lemma lim_le (x : ℝ) (_ : 0 < x) : 1 - exp (-x) ≤ x := by linarith [add_one_le_exp (-x)]

lemma dual_lim {r : ℝ} (hr : 0 < r) :
    exp (-r) ≤ dual (fun x => 1-exp (-x)) (t₀ r) := by
  apply le_trans _ (le_ciSup (dual_bdd lim_le (Cert.t₀_bounds hr.le).1) ⟨r, hr⟩)
  change exp (-r) ≤ (1-exp (-r) - t₀ r)/r
  rw [le_div_iff₀ hr]
  unfold t₀
  exact le_of_eq (by ring)

lemma cell_exists (z : Grid) {w : ℝ} (hw : 0 < w) (j : ℕ) (hj : j ≤ z.m)
    (hb : j < z.m → w ≤ z.x (j+1)) :
    ∃ k ≤ j, w ∈ z.cell k := by
  induction j with
  | zero => exact ⟨0, le_rfl, z.start.symm ▸ hw.le, hb⟩
  | succ j ih =>
    by_cases h : z.x (j+1) ≤ w
    · exact ⟨j+1,le_rfl,h,hb⟩
    · obtain ⟨k,hk,hk'⟩ := ih (by omega) (fun _ => (lt_of_not_ge h).le)
      exact ⟨k,by omega,hk'⟩

lemma le_prefix (A : ℕ → ℕ → ℝ) (i : ℕ) {j k : ℕ} (h : k ≤ j) :
    A i k ≤ prefixMax A i j :=
  le_csSup ((Set.finite_Iic j).image (A i)).bddAbove ⟨k,h,rfl⟩

lemma prefix_mono (A : ℕ → ℕ → ℝ) (i : ℕ) {j m : ℕ} (h : j ≤ m) :
    prefixMax A i j ≤ prefixMax A i m := by
  unfold prefixMax
  refine csSup_le ?_ ?_
  · exact ⟨_,⟨j,mem_Iic.mpr le_rfl,rfl⟩⟩
  rintro _ ⟨k,hk,rfl⟩
  exact le_prefix _ _ ((mem_Iic.mp hk).trans h)

def CellBound (r z : Grid) (A : ℕ → ℕ → ℝ) := ∀ i ≤ r.m, ∀ j ≤ z.m,
  ∀ x ∈ r.cell i, ∀ y ∈ z.cell j, 0 < y → cellExpr x y ≤ A i j

lemma point (hX : Regular X) (ha : Speeds a) (hq : q a ≤ 0.01)
    {r z : Grid} {A : ℕ → ℕ → ℝ} (hA : CellBound r z A)
    {i j : ℕ} (hi : i ≤ r.m) (hj : j ≤ z.m)
    {s : ℝ} (hs : 0 < s) (hcell : s ∈ r.cell i)
    (hcut : j < z.m → ∃ y > 0, y ≤ z.x (j+1) ∧ t₀ s ≤ T X a y) :
    Z X a (t₀ s) ≤ prefixMax A i j := by
  have hp := q_pos hX ha
  have aux (w : ℝ) (hw : 0 < w) (hb : j < z.m → w ≤ z.x (j+1)) :
      (curve X a w - t₀ s)/w ≤ exp (-s) + q a * prefixMax A i j := by
    obtain ⟨k,hk,hc⟩ := cell_exists z hw j hj hb
    exact (trial hX ha hq hw).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((hA i hi k (hk.trans hj) s hcell w hc hw).trans (le_prefix A i hk)) hp.le))
  rw [Z, div_le_iff₀ hp, sub_le_iff_le_add, mul_comm, add_comm]
  apply le_trans _ (add_le_add (dual_lim hs) le_rfl)
  apply ciSup_le
  intro w
  by_cases hb : j < z.m → w.val ≤ z.x (j+1)
  · exact aux _ w.property hb
  · push Not at hb
    obtain ⟨y,hy,hy',ht⟩ := hcut hb.1
    exact (tangent hX ha hy (hy'.trans hb.2.le) ht).trans (aux _ hy fun _ => hy')

end Sharp.FO.Loss
