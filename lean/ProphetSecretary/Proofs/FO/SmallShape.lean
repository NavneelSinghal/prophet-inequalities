module

public import ProphetSecretary.Proofs.FO.Small

/-! Locating the peak and the closest pair of endpoints of two finite cells
(free-order.tex:1964–1988). -/
@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Small
open Loss

def D (r z : ℝ) := (exp (-z)+(z-1-r)*exp (-r))/z

def R (z : ℝ) := z*exp (-z)*factor (min (0.1*z) 1)

lemma cell_eq (r z : ℝ) : cellExpr r z = R z - 100*D r z := by
  unfold cellExpr R D factor
  ring

lemma D_nn (r : ℝ) {z : ℝ} (hz : 0 < z) : 0 ≤ D r z :=
  div_nonneg (nonneg_loss r z) hz.le

lemma r_deriv (r z : ℝ) : HasDerivAt (fun x => D x z) ((r-z)*exp (-r)/z) r := by
  convert (((((hasDerivAt_id' r).const_sub (z-1)).mul
    ((hasDerivAt_id' r).neg.exp)).const_add (exp (-z))).div_const z) using 1
  · rfl
  · simp only [Pi.neg_apply]
    ring

lemma z_deriv (r z : ℝ) (hz : 0 < z) :
    HasDerivAt (D r) ((t₀ z-t₀ r)/z^2) z := by
  convert (((hasDerivAt_id' z).neg.exp.add
    ((((hasDerivAt_id' z).sub_const 1).sub_const r).mul_const (exp (-r)))).div
    (hasDerivAt_id' z) hz.ne') using 1
  · rfl
  · simp only [Pi.add_apply,Pi.neg_apply,t₀]
    ring

lemma left_gap {r z s w : ℝ} (hr : 0 ≤ r) (hz : 0 < z) (hrs : r ≤ s)
    (hs : s ≤ w) (hw : 0 < w) (hwz : w ≤ z) : D s w ≤ D r z := by
  have hm : MonotoneOn (D s) (Icc w z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc w z)
      (fun x hx => (z_deriv s x (hw.trans_le hx.1)).continuousAt.continuousWithinAt)
      (f' := fun x => (t₀ x - t₀ s)/x^2)
      (fun x hx => (z_deriv s x (hw.trans_le (interior_subset hx).1)).hasDerivWithinAt) ?_
    intro x hx
    have hh := hs.trans (interior_subset (s := Icc w z) hx).1
    have hs' := hr.trans hrs
    exact div_nonneg (sub_nonneg.mpr (t_strict.monotoneOn hs' (hs'.trans hh) hh)) (sq_nonneg _)
  have hn : AntitoneOn (fun x => D x z) (Icc r s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r s)
      (fun x _ => (r_deriv x z).continuousAt.continuousWithinAt)
      (f' := fun x => (x-z)*exp (-x)/z) (fun x _ => (r_deriv x z).hasDerivWithinAt) ?_
    intro x hx
    have hh := (interior_subset (s := Icc r s) hx).2.trans (hs.trans hwz)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (exp_pos _).le) hz.le
  exact (hm (left_mem_Icc.mpr hwz) (right_mem_Icc.mpr hwz) hwz).trans
    (hn (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs) hrs)

lemma right_gap {r z s w : ℝ} (hz : 0 < z) (hzw : z ≤ w)
    (hw : w ≤ s) (hsr : s ≤ r) : D s w ≤ D r z := by
  have hm : AntitoneOn (D s) (Icc z w) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z w)
      (fun x hx => (z_deriv s x (hz.trans_le hx.1)).continuousAt.continuousWithinAt)
      (f' := fun x => (t₀ x - t₀ s)/x^2)
      (fun x hx => (z_deriv s x (hz.trans_le (interior_subset hx).1)).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset (s := Icc z w) hx
    have hh := hx'.2.trans hw
    have hx₀ := hz.le.trans hx'.1
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (t_strict.monotoneOn hx₀ (hx₀.trans hh) hh)) (sq_nonneg _)
  have hn : MonotoneOn (fun x => D x z) (Icc s r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s r)
      (fun x _ => (r_deriv x z).continuousAt.continuousWithinAt)
      (f' := fun x => (x-z)*exp (-x)/z) (fun x _ => (r_deriv x z).hasDerivWithinAt) ?_
    intro x hx
    have hh := (hzw.trans hw).trans (interior_subset (s := Icc s r) hx).1
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hh) (exp_pos _).le) hz.le
  exact (hm (left_mem_Icc.mpr hzw) (right_mem_Icc.mpr hzw) hzw).trans
    (hn (left_mem_Icc.mpr hsr) (right_mem_Icc.mpr hsr) hsr)

lemma peak_deriv (z : ℝ) :
    HasDerivAt (fun x => x*exp (-x)) ((1-z)*exp (-z)) z := by
  convert (hasDerivAt_id' z).mul ((hasDerivAt_id' z).neg.exp) using 1
  · simp only [Pi.neg_apply]
    ring

lemma peak_left : MonotoneOn (fun x => x*exp (-x)) (Iic (1:ℝ)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _) (by fun_prop)
    (f' := fun x => (1-x)*exp (-x)) (fun x _ => (peak_deriv x).hasDerivWithinAt) ?_
  exact fun _ hx => mul_nonneg (sub_nonneg.mpr (interior_subset hx)) (exp_pos _).le

lemma peak_right : AntitoneOn (fun x => x*exp (-x)) (Ici (1:ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (by fun_prop)
    (f' := fun x => (1-x)*exp (-x)) (fun x _ => (peak_deriv x).hasDerivWithinAt) ?_
  exact fun _ hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx))
    (exp_pos _).le

lemma factor_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ factor z := by unfold factor; positivity

lemma factor_mono {z w : ℝ} (hz : 0 ≤ z) (hw : z ≤ w) : factor z ≤ factor w := by
  unfold factor
  linarith [pow_le_pow_left₀ hz hw 2]

lemma R_le {z : ℝ} (hz : 0 ≤ z) : R z ≤ z*exp (-z) := by
  apply mul_le_of_le_one_right (mul_nonneg hz (exp_pos _).le)
  exact (factor_mono (by positivity) (min_le_right _ _)).trans (by norm_num [factor])

lemma R_one {z : ℝ} (hz : 0 ≤ z) : R z ≤ 1 := by
  refine (R_le hz).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith [add_one_le_exp z]

end Sharp.FO.Small
