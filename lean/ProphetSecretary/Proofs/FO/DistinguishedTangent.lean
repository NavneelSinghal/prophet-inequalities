module

public import ProphetSecretary.Proofs.FO.DistinguishedCommon

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big

/-- Linear lower bound on each factor in the reciprocal variable
h = 1/z − 1/x, with a sign condition on the change. The sign makes
the product of the two first-order changes nonnegative. -/
structure Supports (h A u v : ℝ) : Prop where
  nn : 0 ≤ u
  lower : u+h*v ≤ A
  up : 0 ≤ h → u ≤ A
  down : h ≤ 0 → A ≤ u

lemma Supports.mul {h A B u v r s : ℝ} (a : Supports h A u v) (b : Supports h B r s)
    (hA : 0 ≤ A) : Supports h (A*B) (u*r) (v*r+u*s) := by
  refine ⟨mul_nonneg a.nn b.nn, ?_, ?_, ?_⟩
  · have e : 0 ≤ (A-u)*(B-r) := by
      rcases le_total 0 h with l|l
      · exact mul_nonneg (sub_nonneg.mpr (a.up l)) (sub_nonneg.mpr (b.up l))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (a.down l)) (sub_nonpos.mpr (b.down l))
    linarith only [e,mul_le_mul_of_nonneg_right a.lower b.nn,mul_le_mul_of_nonneg_left b.lower a.nn]
  · intro l
    exact mul_le_mul (a.up l) (b.up l) b.nn hA
  · intro l
    exact (mul_le_mul_of_nonneg_left (b.down l) hA).trans (mul_le_mul_of_nonneg_right (a.down l) b.nn)

lemma Supports.pow {h A u v : ℝ} (a : Supports h A u v) (ha : 0 ≤ A) (k : ℕ) :
    Supports h (A^k) (u^k) (k*v*u^(k-1)) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨zero_le_one,by simp,fun _ => le_rfl,fun _ => le_rfl⟩
  | succ k ih =>
    have b := ih.mul a (pow_nonneg ha k)
    rw [pow_succ,pow_succ]
    convert b using 1
    cases k <;> simp [pow_succ]; ring

lemma affine_factor {x z d : ℝ} (hd : 0 ≤ d) (hz : 0 < z) (h : d ≤ z) :
    Supports (1/z-1/x) (max (1-d/x) 0) (1-d/z) d := by
  have b := sub_nonneg.mpr ((div_le_one hz).mpr h)
  have he : 1-d/z+(1/z-1/x)*d = 1-d/x := by simp only [div_eq_mul_inv]; ring
  refine ⟨b,he.le.trans (le_max_left _ _),?_,?_⟩
  · intro t
    exact (le_add_of_nonneg_right (mul_nonneg t hd)).trans (he.le.trans (le_max_left _ _))
  · intro t
    exact max_le (he.ge.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg t hd))) b

lemma exp_factor {x z l : ℝ} (hl : 0 ≤ l) :
    Supports (1/z-1/x) (exp (-l/x)) (exp (-l/z)) (l*exp (-l/z)) := by
  have eq : -l/x = -l/z + (1/z-1/x)*l := by simp only [div_eq_mul_inv]; ring
  refine ⟨(exp_pos _).le,?_,?_,?_⟩
  · rw [eq,exp_add]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp ((1/z-1/x)*l)) (exp_pos (-l/z)).le]
  · intro h
    rw [exp_le_exp,eq]
    exact le_add_of_nonneg_right (mul_nonneg h hl)
  · intro h
    rw [exp_le_exp,eq]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h hl)

def prod0 (D l : ℝ) (k : ℕ) (z : ℝ) := (1-D/z)^(k-1)*exp (-l/z)
def prodAt (D w l : ℝ) (k : ℕ) (z : ℝ) := prod0 D l k z*(1-D/z)*(1-w/z)
def nu (D w l : ℝ) (k : ℕ) (z : ℝ) :=
  l*prodAt D w l k z + k*D*prod0 D l k z*(1-w/z)+w*prod0 D l k z*(1-D/z)
def sigma (D w l : ℝ) (k : ℕ) (z : ℝ) := 1-prodAt D w l k z-nu D w l k z/z

/-- The tangent bound from Appendix A.4. Applying the supporting lines
directly to the reciprocal factors proves the inequality on both sides
of z, including x ≤ D where the first factor vanishes. -/
lemma common_tangent {D w l z x : ℝ} {k : ℕ} (hk : 0 < k)
    (hw : w ∈ Icc 0 D) (hl : 0 ≤ l) (hz : D < z) (hx : 0 < x) :
    common D w l k x ≤ nu D w l k z + sigma D w l k z*x := by
  have hd := hw.1.trans hw.2
  have zp := hd.trans_lt hz
  have first := (affine_factor (x := x) hd zp hz.le).pow (le_max_right _ _) k
  have second := affine_factor (x := x) hw.1 zp (hw.2.trans hz.le)
  have hp := (pow_nonneg (le_max_right (1-D/x) 0) k)
  have all := (first.mul second hp).mul (exp_factor hl)
    (mul_nonneg hp (le_max_right _ _))
  have b : prodAt D w l k z + (1/z-1/x)*nu D w l k z ≤
      max (1-D/x) 0 ^ k * max (1-w/x) 0 * exp (-l/x) := by
    apply le_trans _ all.lower
    apply le_of_eq
    unfold nu prodAt prod0
    rw [show (1-D/z)^k = (1-D/z)^(k-1)*(1-D/z) from
      (pow_sub_one_mul hk.ne' (1-D/z)).symm]
    ring
  have e : common D w l k x =
      x*(1-max (1-D/x) 0 ^ k * max (1-w/x) 0 * exp (-l/x)) := by
    rw [common]
    split
    · next h =>
      rw [max_eq_right (sub_nonpos.mpr ((one_le_div hx).mpr h)),zero_pow hk.ne']
      ring
    · next h =>
      have d := le_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr ((div_le_one hx).mpr d)),
        max_eq_left (sub_nonneg.mpr ((div_le_one hx).mpr (hw.2.trans d)))]
  rw [e,sigma]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left b _) hx.le)
  apply le_of_eq
  field_simp
  ring

lemma common_one {D w l x : ℝ} {k : ℕ} (hk : 0 < k) (hw : w ∈ Icc 0 D)
    (hl : 0 ≤ l) (he : k*D+w+l = 1) (hx : 0 < x) : common D w l k x ≤ 1 := by
  have hd := hw.1.trans hw.2
  have kd : D ≤ k*D := le_mul_of_one_le_left hd (by exact_mod_cast hk)
  rw [common]
  split
  · linarith [hw.1]
  next h =>
    have d := le_of_not_ge h
    have a := sub_nonneg.mpr ((div_le_one hx).mpr d)
    have b := sub_nonneg.mpr ((div_le_one hx).mpr (hw.2.trans d))
    have f := one_add_mul_le_pow (show (-2:ℝ) ≤ -(D/x) by linarith) k
    simp only [← sub_eq_add_neg,mul_neg] at f
    have v := pow_le_one₀ a (sub_le_self _ (div_nonneg hd hx.le)) (n := k)
    have z := mul_nonneg (sub_nonneg.mpr v) (div_nonneg hw.1 hx.le)
    have s := (mul_le_of_le_one_left b v).trans (sub_le_self _ (div_nonneg hw.1 hx.le))
    have zz := mul_nonneg (sub_nonneg.mpr s) (div_nonneg hl hx.le)
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (-l/x)) (mul_nonneg (pow_nonneg a k) b)
    have ub : 1-(1-D/x)^k*(1-w/x)*exp (-l/x) ≤ (k*D+w+l)/x := by
      simp only [div_eq_mul_inv] at *
      linarith only [f,z,zz,t]
    exact (mul_le_mul_of_nonneg_left ub hx.le).trans (by rw [mul_div_cancel₀ _ hx.ne',he])

end Sharp.FO.Big
