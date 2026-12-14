module

public import ProphetSecretary.Proofs.Prices.Move
public import ProphetSecretary.Proofs.Prices.Moment
public import ProphetSecretary.Proofs.Prices.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding the range exclusions and the tangent test for the moment. -/
@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

private theorem sig_le (b : Box) (x M : ℕ) :
    val (b.sig x M) ≤ Grid.sig (val x) (val M) (val b.Q) := by
  refine (lo_le _ _).trans ?_
  rw [twice,val_sub_pos,val_add,val_one,Grid.sig]

namespace State.Bounds
variable {b : Box} {s : State} {u : Data}
variable (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) (hc : u.scalars)

include hs hb h hc in
theorem no_badRange : ¬b.badRange s := by
  have hv := h.bV.trans hs.V
  have ha : val b.low - val b.a ≤ u.b-u.a := by
    rw [Box.low,val_add,add_sub_cancel_left]
    exact hb.h.1
  have hσ := Grid.sig_second hb.a.1 h.ab.le ha hs.M hb.Q
  have hd := Grid.sig_first (le_min hb.d.1 (hb.d.1.trans h.da.le)) hs.M hb.Q
  intro hp
  rcases hp with he|he|he|he|he|he|he
  · exact (val_lt.mpr he).not_ge ((hb.b_bounds h).1.trans hv)
  · exact (val_lt.mpr he).not_ge
      ((add_dn (hb.db h).1 val_half.le).trans (h.dbV.trans hs.V))
  · exact (val_lt.mpr he).not_ge (val_Vmin.le.trans (h.V.1.le.trans hs.V))
  · exact (val_lt.mpr he).not_ge
      ((dn_of hb.w.1 hb.a.1).trans (hc.2.2.1.1.trans hs.M))
  · apply (val_lt.mpr he).not_ge
    rw [val_add,val_sub_pos,val_max,val_one]
    exact (add_le_add (sig_le _ _ _) le_rfl).trans (hσ.trans h.σb)
  · exact (val_lt.mpr he).not_ge
      ((sig_le _ _ _).trans (hd.trans (h.σd.trans (h.2.1.2.trans val_c.ge))))
  · exact (val_lt.mpr he).not_ge
      ((dn_of (hb.rates h).1 hb.a.1).trans (hc.2.2.2.2.1.1.trans hs.K))

private theorem moment_sqrt (x : ℕ) :
    val (root (S+lo (dn c₀ (p2 x)) (S-c₀))) ≤ sqrt (1+(0.72/0.28)*(val x)^2) ∧
    sqrt (1+(0.72/0.28)*(val x)^2) ≤ val (root (S+hi (up c₀ (m2 x)) (S-c₀))+1) := by
  have hd : val (S-c₀) = 0.28 := by
    rw [val_sub (by decide : c₀ ≤ S),val_one,val_c₀]
    norm_num
  rw [div_mul_eq_mul_div]
  constructor
  · exact (root_le _).trans (sqrt_le_sqrt (add_dn val_one.le
      (lo_of (dn_of val_c₀.le (p2_le x)) hd.ge (by norm_num))))
  · exact (sqrt_le_sqrt (add_up val_one.ge (hi_of
      (up_of val_c₀.ge (le_m2 x) (sq_nonneg _)) hd.le (by rw [hd]; norm_num)))).trans (le_root _)

private theorem moment_slope (x : ℕ) :
    val (lo (dn c₀ x) (up (S-c₀) (root (S+hi (up c₀ (m2 x)) (S-c₀))+1))) ≤
      (0.72/0.28)*val x/sqrt (1+(0.72/0.28)*(val x)^2) := by
  have hd : val (S-c₀) = 0.28 := by
    rw [val_sub (by decide : c₀ ≤ S),val_one,val_c₀]
    norm_num
  rw [div_mul_eq_mul_div,← div_mul_eq_div_div]
  exact lo_of (dn_of val_c₀.le le_rfl)
    (up_of hd.ge (moment_sqrt x).2 (sqrt_nonneg _)) (by positivity)

include hs hb h hc in
theorem no_moment : ¬b.moment s := by
  have hd : val (lo (dn (S-b.F) s.area) c) ≤ (1-u.θ)*u.I/u.g :=
    lo_of (dn_of (by rw [val_sub hb.theta,val_one]; exact sub_le_sub_left hb.t.2 _) hs.I)
      (h.2.1.2.trans val_c.ge) h.g_pos
  have ht := moment_slope (b.q+s.r)
  have hy := (moment_sqrt (b.q+s.r)).1
  rw [val_add b.q s.r] at ht hy
  have he := Data.moment_test h hc ⟨nn _,hb.q⟩ ⟨nn _,hs.r⟩ (hb.b_bounds h).2 (hb.db h).2 hd ht
  have hx : 0 ≤ 1 - (val b.q + val s.r) := by
    linarith only [hb.q,hs.r,show u.r ≤ 1-u.q from h.r.2]
  let x := b.q+s.r
  let Y := root (S+hi (up c₀ (m2 x)) (S-c₀))+1
  let l := lo (dn c₀ x) (up (S-c₀) Y)
  have hp := up_of (pos_up (le_refl (val b.B)) (le_refl (val l)))
    (sub_up val_one.ge (val_add b.q s.r).le) hx
  intro ht'
  apply (val_lt.mpr ht').not_ge
  simp only [val_add,val_one]
  linarith only [he,hy,hp,le_up b.q b.Mu,le_up s.r b.B]

end State.Bounds
end Sharp.Prices.Cert
