module

public import ProphetSecretary.Proofs.Prices.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

namespace State.Bounds
variable {b : Box} {s : State} {u : Data}
variable (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) (hc : u.scalars)

include hs hb h hc

theorem Vnext : u.V ≤ val (b.Vnext s) := by
  rw [Box.Vnext,val_min]
  refine le_min hs.V ?_
  have hθ : val b.F ∈ Icc u.θ 1 := ⟨hb.t.2, (val_le.mpr hb.theta).trans val_one.le⟩
  have hv := Data.V_update h hc ⟨nn _,hb.q⟩ ⟨nn _,hs.r⟩ (hb.b_bounds h).2 (hb.db h).2 hθ hs.I
  have hz : 1-val b.q-val s.r = val (b.z s) := by
    rw [Box.z,val_sub (hs.r_le hb h),Box.q,
      val_sub (hb.cap.trans (by decide : Wmax ≤ S)),val_one,sub_sub_cancel]
  rw [hz] at hv
  have hden : up c (b.z s) < S := by
    refine lt_of_le_of_lt ?_ (show up c Wmax < S by decide)
    have hz' := (Nat.sub_le b.W s.r).trans hb.cap
    unfold Box.z up ce
    gcongr
  refine hv.trans (hi_of (sub_up ?_ ?_) ?_ (val_pos.mpr (Nat.sub_pos_of_lt hden)))
  · exact up_nn val_c.ge (add_up (add_up val_one.ge
      (le_up _ _)) (le_up _ _))
      (by norm_num [high])
  · exact dn_of (by rw [val_sub hb.theta,val_one]) le_rfl
  · rw [val_sub hden.le,val_one]
    exact sub_le_sub_left (up_nn val_c.ge le_rfl (by norm_num [high])) _

theorem Mnext : u.Mo ≤ val (b.Mnext s) := by
  rw [Box.Mnext,val_min]
  have hm := Data.Mo_update h hc hb.w.2 ⟨nn _,hs.r⟩ (hs.Vnext hb h hc)
    (hb.b_bounds h).2 ⟨nn _,hs.I⟩
  rw [← val_sub (hs.r_le hb h)] at hm
  exact le_min hs.M (hm.trans (sub_up
    (add_up (le_up _ _) (le_up _ _)) (lo_of le_rfl val_c.ge (by norm_num [high]))))

theorem Knext : u.K ≤ val (b.Knext s) := by
  simp only [Box.Knext,val_min]
  have hk := Data.K_update h hc (hs.Mnext hb h hc) (hb.tau h) (hb.rates h).2
    (hs.lb hb h) (hs.Vnext hb h hc) (hb.b_bounds h).2 ⟨nn _,hs.I⟩
  have hL : b.lb s ≤ b.L := val_le.mp (hs.lb hb h).2
  rw [← val_sub hL,← val_min] at hk
  exact le_min hs.K (hk.trans (min_le_min (le_hi _ _) (sub_up
    (add_up (le_up _ _) (le_up _ _)) (lo_of le_rfl val_c.ge (by norm_num [high])))))

theorem move : (b.move s).Bounds u :=
  ⟨hs.r,hs.I,hs.Mnext hb h hc, hs.Vnext hb h hc,hs.Knext hb h hc⟩

end State.Bounds
end Sharp.Prices.Cert
