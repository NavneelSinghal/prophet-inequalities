module

public import ProphetSecretary.Proofs.Prices.ChordJump
public import ProphetSecretary.Proofs.Prices.ChordClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interpolate the two factors of the density separately. The lower
bound for the gain comes from concavity of one minus an exponential. -/
@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

private theorem line_le_line {x y X Y t : ℝ} (ht : t ∈ Icc 0 1)
    (hx : x ≤ X) (hy : y ≤ Y) : line x y t ≤ line X Y t :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)

private theorem line_nn (x y : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ line (val x) (val y) t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (nn _)) (mul_nonneg ht.1 (nn _))

variable {b : Box} {s : State} {u : Data}
private theorem gain_bound (hb : b.Contains u) (h : u.ranges) (k : ℕ) :
    val (b.gain k) ≤ 1 - exp (-u.l * val k) := by
  let y := dn k b.ell
  let v := y+p2 y/2+p3 y/6
  have hy : val y ≤ u.l * val k := by rw [mul_comm]; exact dn_of le_rfl (hb.rates h).1
  have hv : val v ≤ Grid.cubic (val y) :=
    add_dn (add_dn le_rfl (fl2 (p2_le _))) (fl6 (p3_le _))
  have hv₀ := nn v
  have he : 1+val v ≤ exp (u.l * val k) :=
    (add_le_add_right hv _).trans ((Grid.cubic_le_exp (nn y)).trans (exp_le_exp.mpr hy))
  have hp := one_div_le_one_div_of_le (by linarith : 0 < 1+val v) he
  refine (lo_of le_rfl (add_up val_one.ge le_rfl) (by linarith : (0:ℝ) < 1+val v)).trans ?_
  rw [neg_mul,exp_neg,← one_div]
  refine le_trans ?_ (sub_le_sub_left hp 1)
  have := show 0 < 1+val v by linarith
  field_simp
  linarith

private theorem gain_line (hb : b.Contains u) (h : u.ranges)
    {k j : ℕ} {t v : ℝ} (ht : t ∈ Icc 0 1)
    (hσ : line (val k) (val j) t ≤ u.σ v) :
    line (val (b.gain k)) (val (b.gain j)) t ≤ 1-exp (-u.l*u.σ v) := by
  have hd := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hσ (neg_nonpos.mpr h.l_pos.le))
  have he := convexOn_exp.2 (mem_univ (-u.l*val k)) (mem_univ (-u.l*val j))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at he
  rw [show -u.l * line (val k) (val j) t = (1-t)*(-u.l*val k)+t*(-u.l*val j)
    by unfold line; ring] at hd
  refine (line_le_line ht (gain_bound hb h k) (gain_bound hb h j)).trans ?_
  unfold line
  linarith only [hd.trans he]

private theorem credit_line {right : Bool} {x y : ℕ} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hx : b.boundJ s right x ≤ S) (hy : b.boundJ s right y ≤ S) :
    line (val (b.credit s right x)) (val (b.credit s right y)) t ≤
      val b.q * pos (1 - line (val (b.boundJ s right x)) (val (b.boundJ s right y)) t) := by
  unfold Box.credit
  refine (line_le_line ht (dn_le _ _) (dn_le _ _)).trans ?_
  rw [val_sub hx,val_sub hy,val_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (nn _))
  unfold line
  exact le_of_eq (by ring)

private theorem boost_line (b : Box) (s : State) (right : Bool) (x y : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    line (val (b.boost s right y x)) (val (b.boost s right y y)) t ≤
      1 + val (b.phi s right y) *
      line (val (b.gain (b.clock s right x))) (val (b.gain (b.clock s right y))) t / 2 := by
  unfold Box.boost
  refine (line_le_line ht (add_dn val_one.le (fl2 (dn_le _ _)))
    (add_dn val_one.le (fl2 (dn_le _ _)))).trans ?_
  unfold line
  exact le_of_eq (by ring)

theorem State.Bounds.density_line (hs : s.Bounds u) (hb : b.Contains u)
    (h : u.ranges) (hc : u.scalars) {right : Bool} {x y : ℕ}
    (hx : b.startX right ≤ x) (hxy : x < y) (hy : y ≤ b.stopX right)
    (hM : y ≤ s.M ∨ s.M ≤ x) (hj : b.boundJ s right x ≤ S)
    (hk : b.boundJ s right y ≤ S) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    line (val (b.credit s right x)) (val (b.credit s right y)) t *
      line (val (b.boost s right y x)) (val (b.boost s right y y)) t ≤
      u.density u.σ (b.offset u right + line (val x) (val y) t) := by
  obtain ⟨hv,ha,hσ,hφ⟩ := hs.clock_line hb h hx hxy hy hM ht
  have ht' := Ioo_subset_Icc_self ht
  have hJ := hs.jump_line hb h hc ht' hv ha hσ
  refine le_trans ?_ (Grid.density_lower h ⟨nn _,hb.q⟩ hJ ⟨nn _,hφ⟩
    ⟨line_nn _ _ ht',gain_line hb h ht' hσ⟩)
  exact mul_le_mul (credit_line ht' hj hk) (boost_line b s right x y ht')
    (line_nn _ _ ht') (mul_nonneg (nn _) (le_max_right _ _))

end Sharp.Prices.Cert
