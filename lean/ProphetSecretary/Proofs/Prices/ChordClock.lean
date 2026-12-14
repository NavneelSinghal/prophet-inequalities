module

public import ProphetSecretary.Proofs.Prices.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On each side of the split at M the positive part is affine. Above
the threshold a the displacement and the additional clock time increase
at the same rate. The right endpoint therefore bounds their ratio. -/
@[expose] public section
open Real Set
namespace Sharp.Prices.Cert
namespace State.Bounds
variable {b : Box} {s : State} {u : Data} {x y : ℕ} {t : ℝ}

private theorem inside (hxy : x < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    line (val x) (val y) t ∈ Ioo (val x) (val y) := by
  have hh := sub_pos.mpr (val_lt.mpr hxy)
  unfold line
  constructor
  · linarith only [mul_pos ht.1 hh]
  · linarith only [mul_pos (sub_pos.mpr ht.2) hh]

private theorem pos_line {m : ℕ} (hxy : x < y) (hm : y ≤ m ∨ m ≤ x)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    line (pos (val x - val m)) (pos (val y - val m)) t =
      pos (line (val x) (val y) t - val m) := by
  have hv := inside hxy ht
  unfold pos
  rcases hm with he | he
  · have hy := val_le.mpr he
    rw [max_eq_right (sub_nonpos.mpr ((val_lt.mpr hxy).le.trans hy)),
      max_eq_right (sub_nonpos.mpr hy),max_eq_right (sub_nonpos.mpr (hv.2.le.trans hy))]
    simp [line]
  · have hx := val_le.mpr he
    rw [max_eq_left (sub_nonneg.mpr hx),
      max_eq_left (sub_nonneg.mpr (hx.trans (val_lt.mpr hxy).le)),
      max_eq_left (sub_nonneg.mpr (hx.trans hv.1.le))]
    unfold line
    ring

private theorem left_clock (b : Box) (s : State)
    (hxy : x < y) (hM : y ≤ s.M ∨ s.M ≤ x) (ht : t ∈ Ioo (0:ℝ) 1) :
    line (val (b.clock s false x)) (val (b.clock s false y)) t ≤
      Grid.sig (line (val x) (val y) t) (val s.M) (val b.Q) := by
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (b.sig_le x s.M) (sub_nonneg.mpr ht.2.le))
    (mul_le_mul_of_nonneg_left (b.sig_le y s.M) ht.1.le)) ?_
  unfold Grid.sig
  rw [← pos_line hxy hM ht]
  unfold line
  exact le_of_eq (by ring)

private theorem right_clock (b : Box) (s : State)
    (hx : b.a ≤ x) (hxy : x < y) (hM : y ≤ s.M ∨ s.M ≤ x) (ht : t ∈ Ioo (0:ℝ) 1) :
    line (val (b.clock s true x)) (val (b.clock s true y)) t =
      val (b.sig b.a s.M) + pos (line (val x) (val y) t - max (val b.a) (val s.M)) := by
  have hm : y ≤ max s.M b.a ∨ max s.M b.a ≤ x :=
    hM.imp (fun h => h.trans (le_max_left _ _)) (fun h => max_le h hx)
  simp only [Box.clock,ite_true,val_add,val_sub_pos]
  rw [max_comm (val b.a),← val_max,← pos_line hxy hm ht]
  unfold line
  ring

private theorem ratio_bound {d e a T : ℝ} (hd : 0 < d) (he : d ≤ e) (ha : 0 < a)
    (hT : 0 < T) : d / (T*(a+d)) ≤ e / (T*(a+e)) := by
  have hp := hd.trans_le he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hT ha).le]

private theorem right_phi (hb : b.Contains u) (h : u.ranges)
    {v : ℝ} (ha : u.a < v) (hy : v-u.a ≤ val (y-b.a))
    (hc : val s.M ≤ val b.a → val (b.sig b.a s.M) + (v-u.a) ≤ u.σ v) :
    val (b.phi s true y) ≤ u.φ v (u.σ v) := by
  have hzero := val_zero.le.trans (Data.φ_bounds h (u.σ_nonneg v) v).1
  simp only [Box.phi,ite_true]
  split
  next hsig =>
    have hp := val_pos.mpr hsig
    have hm : s.M ≤ b.a := by
      by_contra! hlt
      have hh := hp.trans_le (b.sig_le _ _)
      rw [Grid.sig,pos,max_eq_right (sub_nonpos.mpr (val_le.mpr hlt.le))] at hh
      simp at hh
    specialize hc (val_le.mpr hm)
    have hy' : val (b.clock s true y) = val (b.sig b.a s.M) + val (y-b.a) := by
      simp [Box.clock,max_eq_right hm]
    unfold Box.mult
    dsimp only
    split
    next he =>
      have hden := val_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) he)
      have hd := sub_pos.mpr ha
      have hc' := (add_pos hp hd).trans_le hc
      have hl := dn_of (hb.tau h).2 hy'.le
      have hratio : pos (v-u.a) / (T₀ u.l * u.σ v) ≤
          val (hi (y-b.a) (dn b.tau (b.clock s true y))) := by
        rw [pos,max_eq_left hd.le]
        refine (div_le_div_of_nonneg_left hd.le (mul_pos h.T_pos (add_pos hp hd))
          (mul_le_mul_of_nonneg_left hc h.T_pos.le)).trans ?_
        exact (ratio_bound hd hy hp h.T_pos).trans (hi_of le_rfl hl hden)
      rw [Data.φ,ite_eq_right hc'.ne']
      exact p2_of (pos_dn val_one.le hratio)
    exact hzero
  exact hzero


theorem clock_line (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges)
    {right : Bool} (hx : b.startX right ≤ x) (hxy : x < y) (hy : y ≤ b.stopX right)
    (hM : y ≤ s.M ∨ s.M ≤ x) (ht : t ∈ Ioo (0:ℝ) 1) :
    let v := b.offset u right + line (val x) (val y) t
    line (val x) (val y) t ≤ v ∧ (if right then u.a < v else v ≤ u.a) ∧
      line (val (b.clock s right x)) (val (b.clock s right y)) t ≤ u.σ v ∧
      val (b.phi s right y) ≤ u.φ v (u.σ v) := by
  intro v
  have hv := inside hxy ht
  cases right
  · have hu : line (val x) (val y) t ≤ val b.d + val b.g :=
      hv.2.le.trans ((val_le.mpr (show y ≤ b.d+b.g from hy)).trans_eq (val_add _ _))
    have he : v = u.d-val b.d + line (val x) (val y) t := rfl
    have hm : line (val x) (val y) t ≤ v := by linarith only [he,hb.d.1]
    have ha : v ≤ u.a := by linarith only [hu,he,hb.g.1]
    refine ⟨hm,ha,?_,?_⟩
    · exact (left_clock b s hxy hM ht).trans
        (Grid.sig_first (le_min hm (hm.trans ha)) hs.M hb.Q)
    · rw [Data.φ_below ha]
      exact val_one.le
  · have hx' : b.a ≤ x := hx
    have hl := (val_le.mpr hx').trans_lt hv.1
    have he : v = u.a-val b.a + line (val x) (val y) t := rfl
    have ha : u.a < v := by linarith only [he,hl]
    have hd : line (val x) (val y) t - val b.a = v-u.a := by linarith only [he]
    have hu := Grid.sig_second hb.a.1 ha.le hd.le hs.M hb.Q
    have hc := (add_le_add (b.sig_le b.a s.M) le_rfl).trans hu
    refine ⟨by linarith only [he,hb.a.1],ha,?_,?_⟩
    · rw [right_clock b s hx' hxy hM ht]
      exact hc
    · refine right_phi hb h ha ?_ ?_
      · rw [← hd]
        exact sub_up hv.2.le le_rfl
      · intro hm
        rw [max_eq_left hm,hd,pos,max_eq_left (sub_nonneg.mpr ha.le)] at hc
        exact hc

end State.Bounds
end Sharp.Prices.Cert

