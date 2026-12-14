module

public import ProphetSecretary.Proofs.Prices.Move
public import ProphetSecretary.Proofs.Prices.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounding the endpoint loss and the quadratic bound for the comparison
at the upper amount. We enclose the vertex from both sides. -/
@[expose] public section
open Real Set
namespace Sharp.Prices.Cert
namespace State.Bounds
variable {b : Box} {s : State} {u : Data}

private theorem pre_upper (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) :
    u.preMax ≤ val (b.pre s) := by
  have hl := (hb.rates h).2
  have hm := hs.lb hb h
  have hu := Data.pre_upper h hl hm.1 (hb.tau h).2 (hb.smax h)
  let ω := min (1/2) (2*val b.smax^2)
  have he : ω ≤ val b.weight := by
    rw [Box.weight,val_min,val_half]
    exact min_le_min le_rfl (double_up (le_m2 _))
  have ha := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hm.2)
  rw [Box.pre,val_min]
  refine hu.trans (min_le_min (sub_up val_one.ge le_rfl) ?_)
  refine le_trans ?_ (add_up (le_up b.weight b.L)
    (up_of (sub_up val_half.ge le_rfl) le_rfl (nn (b.lb s))))
  change ω * _ + (1/2-ω)*_ ≤ _
  linarith only [ha]

private theorem residual (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) :
    val (S-b.pre s-c) ∈ Icc 0 (1-u.preMax-high) := by
  have hh : high ≤ 1-u.preMax := by
    have hu : u.preMax ≤ 1-T₀ u.l := min_le_left _ _
    unfold high
    linarith only [hu,T₀_lower h.1.2]
  have hv := sub_dn val_one.le (hs.pre_upper hb h)
    ((by norm_num [high] : 0 ≤ high).trans hh)
  exact ⟨nn _,sub_dn hv val_c.ge (sub_nonneg.mpr hh)⟩

private theorem cubic_loss (hb : b.Contains u) (h : u.ranges) :
    4*(u.b-u.db)^3/3 ≤ val b.Lloss := by
  apply ce3
  rw [val_mul']
  push_cast
  exact mul_le_mul_of_nonneg_left (m3_of (hb.smax h) (sub_nonneg.mpr h.db_bounds.2.le))
    (by norm_num)

private theorem tail_upper (e : ℕ) :
    Data.tailLoss (val e) ≤ val (m2 (S/2-e) - 2*p3 (S/2-e)/3) := by
  have he : pos (1/2-val e) = val (S/2-e) := by rw [val_sub_pos,val_half]
  rw [Data.tailLoss,he,show (2:ℝ)/3*val (S/2-e)^3 = 2*val (S/2-e)^3/3 by ring]
  exact sub_up (le_m2 _) (fl3 (double_dn (p3_le _)))

private theorem loss_upper (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) :
    max (u.loss 0) (u.loss (u.V-u.b)) ≤ val (b.Hloss s) := by
  have hz := hs.z hb h
  have hv : val (S-b.z s) = 1-val (b.z s) := by
    rw [val_sub (val_le.mp (hz.2.le.trans val_one.ge)),val_one]
  have hp : 0 < val (S-b.z s) := hv.symm ▸ sub_pos.mpr hz.2
  have he := sub_up hs.V (hb.b_bounds h).1
  refine (Data.loss_endpoints h he hz).trans ?_
  simp only [Box.Hloss,val_max]
  refine max_le_max (hi_of val_one.ge ?_ ?_) (add_up (up_of val_c.ge le_rfl (nn _))
    (hi_of (tail_upper _) hv.le hp))
  · rw [val_mul',hv]; norm_num
  · rw [val_mul']; positivity

private theorem beta_lower (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) :
    u.l-u.I/(u.g*(u.b-u.d)) ≤ val (b.L-lo (lo s.area c) b.gap) := by
  rw [← div_div]
  exact sub_up (hb.rates h).2 (lo_of (lo_of hs.I (h.2.1.2.trans val_c.ge) h.g_pos) hb.gap
    (sub_pos.mpr (h.da.trans h.ab)))


theorem no_quadratic (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges)
    (hc : u.scalars) (ht : u.trials) : ¬b.quadratic s := by
  let r := S-b.pre s-c
  let β := lo (lo s.area c) b.gap
  let G₀ := up b.Lloss (b.L-β)
  let G₁ := b.Hloss s-b.Lloss-dn b.tau (dn r c)
  let G₂ := b.Lloss+dn b.tau (p2 c)
  let y := min (b.z s) (hi G₁ G₂)
  let x := min (b.z s) (lo G₁ G₂)
  rintro ⟨hg,hbad⟩
  have hg' : 0 < val G₂ := val_pos.mpr hg
  have hq := Data.quadratic_bound h hc ht (hs.residual hb h)
    (Ioc_subset_Icc_self (hb.tau h)) (cubic_loss hb h) (hs.loss_upper hb h)
    (hs.beta_lower hb h) ⟨nn _,(hb.b_bounds h).1⟩
  have h₀ : val b.Lloss * val (b.L-β) ≤ val G₀ := le_up _ _
  have h₁ : val (b.Hloss s) - val b.Lloss - val b.tau * val r * high ≤ val G₁ := by
    rw [mul_assoc]
    exact sub_up (val_sub_le _ _) (dn_of le_rfl (dn_of le_rfl val_c.le))
  have h₂ : val G₂ ≤ val b.Lloss + val b.tau * high^2 :=
    add_dn le_rfl (dn_of le_rfl (p2_of val_c.le))
  have h₃ := mul_le_mul_of_nonneg_right h₁ h.z_nonneg
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg u.z)
  have hx : val x ≤ min (val (b.z s)) (val G₁ / val G₂) := by
    rw [show x = min (b.z s) (lo G₁ G₂) from rfl,val_min]
    exact min_le_min le_rfl (lo_le _ _)
  have hy : min (val (b.z s)) (val G₁ / val G₂) ≤ val y := by
    rw [show y = min (b.z s) (hi G₁ G₂) from rfl,val_min]
    exact min_le_min le_rfl (le_hi _ _)
  have hv := Data.quadratic_vertex ⟨h.z_nonneg,(hs.z hb h).1⟩ (nn G₁) hg' ⟨nn x,hx⟩ hy
  have hleft : val (S/2+dn (S-c) b.low+dn b.tau (p2 r)/2+dn G₂ (p2 x)/2) ≤
      1/2+(1-high)*val b.low+val b.tau*val r^2/2+val G₂*val x^2/2 := by
    refine add_dn (add_dn (add_dn val_half.le (dn_of ?_ le_rfl))
      (fl2 (dn_of le_rfl (p2_le _)))) (fl2 (dn_of le_rfl (p2_le _)))
    rw [val_sub (by decide : c ≤ S),val_one,val_c]
  have hright : high + val b.Lloss * val (b.L-β) + val G₁*val y ≤
      val (c+G₀+up G₁ y) := add_up (add_up val_c.ge h₀) (le_up _ _)
  apply hbad.not_ge
  refine val_le.mp (hleft.trans (le_trans ?_ hright))
  linarith only [hq,h₃,h₄,hv]

end State.Bounds
end Sharp.Prices.Cert

