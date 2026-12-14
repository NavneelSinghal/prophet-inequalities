module

public import ProphetSecretary.Proofs.Prices.Numbers
public import ProphetSecretary.Proofs.Prices.Rounding
public import ProphetSecretary.Proofs.Prices.Update
public import ProphetSecretary.Proofs.Prices.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

structure State.Bounds (s : State) (u : Data) : Prop where
  r : val s.r ≤ u.r
  I : val s.area ≤ u.I
  M : u.Mo ≤ val s.M
  V : u.V ≤ val s.V
  K : u.K ≤ val s.K

variable {b : Box} {s : State} {u : Data}

namespace Box.Contains

theorem Vcap (hb : b.Contains u) (h : u.ranges) : u.V ≤ val b.Vcap := by
  rw [Box.Vcap,val_min,val_Vmax]
  have h₀ : val (2*(S-c)) = 2*(1-high) := by
    rw [twice,val_sub (by decide : c ≤ S),val_one,val_c]
  refine (Data.V_upper h hb.w.2).trans (min_le_min le_rfl ?_)
  exact hi_of (up_of val_c.ge (add_up val_one.ge le_rfl)
    (add_nonneg zero_le_one (nn _))) h₀.le (val_pos.mpr (by decide))

theorem Kcap (hb : b.Contains u) (h : u.ranges) (hs : u.scalars) : u.K ≤ val b.Kcap := by
  have hk : u.K ≤ val (up b.Vcap b.L) := by
    have hu := (le_min_iff.mp hs.2.2.2.2.1.2).1
    rw [mul_comm] at hu
    exact hu.trans (up_of (hb.Vcap h) (hb.rates h).2 h.l_pos.le)
  unfold Box.Kcap
  dsimp only
  split
  · rename_i he
    rw [val_min]
    refine le_min hk ?_
    have hD := (val_le.mpr he.1).trans val_one.le
    have hd : val b.delta ≤ min (val b.d) (1/2) := by
      rw [Box.delta,val_min,val_min,val_half]
      exact min_le_left _ _
    have hd' := le_min_iff.mp hd
    have ht : val b.delta ∈ Icc 0 (min u.d (1/2)) :=
      ⟨nn _,le_min (hd'.1.trans hb.d.1) hd'.2⟩
    have hbad : val b.D*(1-val b.delta)+max (val b.D) (1/2)*val b.delta^2 < 0.72*val b.q := by
      refine lt_of_le_of_lt ?_ ((val_lt.mpr he.2).trans_le (dn_of val_c₀.le le_rfl))
      refine add_up (up_of le_rfl (sub_up val_one.ge le_rfl) (by linarith [hd'.2]))
        (up_of ?_ (le_m2 _) (sq_nonneg _))
      rw [val_max,val_half]
    have htest := Data.K_test h hs ⟨hb.d.2,hD⟩ ht hb.q (hb.rates h).2 hbad
    exact htest.le.trans (add_up le_rfl (ce2 (up_of le_rfl
      (add_up le_rfl le_rfl) (add_nonneg (nn _) (nn _)))))
  · exact hk

theorem Mcap (hb : b.Contains u) (h : u.ranges) (hs : u.scalars) : u.Mo ≤ val b.Mcap := by
  rw [Box.Mcap,val_min]
  refine le_min ((Data.Mo_initial h hs).trans (up_of hb.w.2 (hb.Vcap h)
    (h.b_pos.trans_le h.bV).le)) ?_
  have hw : u.w < 1 := by linarith [h.w_lt]
  have hl := log_remainder_lower hb.w.1 hw
  rw [log_eq u] at hl
  have he : val (b.ell-b.w) ≤ u.l-u.w := by
    rw [val_sub_pos]
    have h₀ := Real.log_le_sub_one_of_pos (sub_pos.mpr hw)
    have h₁ := log_eq u
    exact max_le hl (by linarith)
  exact hs.2.2.2.2.2.1.trans (sub_up (hb.Kcap h hs) (dn_of he hb.a.1))

theorem start (hb : b.Contains u) (h : u.ranges) (hs : u.scalars) : b.start.Bounds u :=
  ⟨val_zero.le.trans h.r.1.le, val_zero.le.trans (h.I_nonneg hs), hb.Mcap h hs,
    hb.Vcap h, hb.Kcap h hs⟩

end Box.Contains
namespace State.Bounds
variable (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges)

include hs hb h
theorem r_le : s.r ≤ b.W := val_le.mp ((hs.r.trans h.r.2).trans hb.w.2)
theorem z : val (b.z s) ∈ Ico u.z 1 := by
  rw [Box.z,val_sub (hs.r_le hb h)]
  exact ⟨sub_le_sub hb.w.2 hs.r,(sub_le_self _ (nn _)).trans_lt hb.W_lt⟩

theorem lb : val (b.lb s) ∈ Icc u.lb (val b.L) := by
  rw [Box.lb,val_min]
  have hz := hs.z hb h
  exact ⟨le_min ((Data.lb_le h).trans (hb.rates h).2) (log_upper hz.1 hz.2),min_le_left _ _⟩

theorem possible (hscl : u.scalars) : ¬b.impossible s := by
  have hm : u.m ≤ val (up c b.W) :=
    up_of (h.2.1.2.trans val_c.ge) (h.r.2.trans hb.w.2) h.r.1.le
  intro hi
  rcases hi with hi | hi
  · exact hi.not_ge (hs.r_le hb h)
  · exact hi.not_ge (val_le.mp (hs.I.trans (hscl.1.2.trans (up_of hm hb.h.2 (sub_nonneg.mpr h.ab.le)))))
end State.Bounds
end Sharp.Prices.Cert
