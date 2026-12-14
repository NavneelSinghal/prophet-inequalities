module

public import ProphetSecretary.Proofs.Prices.Move
public import ProphetSecretary.Proofs.Prices.Contact
public import ProphetSecretary.Proofs.Prices.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Contact exclusion at the two prices in ran-num.tex. -/
@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

variable {b : Box} {s : State} {u : Data}

theorem Box.Contains.gain (hb : b.Contains u) (h : u.ranges)
    {x : ℝ} {t : ℕ} (ht : val t ≤ u.σ x) :
    val (b.gain t) ≤ 1 - exp (-u.l*u.σ x) := by
  let y := dn t b.ell
  let v := y+p2 y/2+p3 y/6
  have hy : val y ≤ u.l*u.σ x := by rw [mul_comm]; exact dn_of ht (hb.rates h).1
  have hv : val v ≤ Grid.cubic (val y) :=
    add_dn (add_dn le_rfl (fl2 (p2_le _))) (fl6 (p3_le _))
  refine le_trans ?_ (Grid.gain_lower ⟨nn _,hy⟩ ⟨nn _,hv⟩)
  exact lo_of le_rfl (add_up val_one.ge le_rfl) (add_pos_of_pos_of_nonneg zero_lt_one (nn _))

theorem Box.sig_le (b : Box) (X M : ℕ) :
    val (b.sig X M) ≤ Grid.sig (val X) (val M) (val b.Q) := by
  refine lo_of ?_ (add_up val_one.ge le_rfl) (add_pos_of_pos_of_nonneg zero_lt_one (nn _))
  rw [twice,val_sub_pos]

namespace State.Bounds
variable (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) (hc : u.scalars)
include hs hb

theorem sig_first {x : ℝ} {X : ℕ} (hX : val X ≤ min x u.a) :
    val (b.sig X s.M) ≤ u.σ x :=
  (b.sig_le X s.M).trans (Grid.sig_first hX hs.M hb.Q)

include h

theorem rem : u.K-u.l*u.a ≤ val (s.K-dn b.ell b.a) :=
  sub_up hs.K (dn_of (hb.rates h).1 hb.a.1)

include hc in
theorem jump₁ {x : ℝ} {X t : ℕ} (hx : x ≤ u.a) (hX : val X ≤ x) (ht : val t ≤ u.σ x) :
    u.denLoss x (u.σ x) ≤ val (b.jump₁ X t s) := by
  refine (Grid.jump_first h hc hx hX hb.a.2 hb.a.1 ht (hb.rates h).2 (hs.rem hb h) hs.V).trans ?_
  unfold Box.jump₁ Grid.jump₁
  dsimp only
  rw [val_add,val_min]
  refine add_le_add (add_up (up_of le_rfl (pos_up (sub_up le_rfl (fl2 le_rfl)) le_rfl)
    (le_max_right _ _)) le_rfl) (min_le_min (ce2 (le_up _ _)) ?_)
  rw [div_mul_eq_mul_div]
  exact ce2 (up_of (le_m2 _) (pos_up (ce4 (sub_up le_rfl le_rfl)) le_rfl) (le_max_right _ _))

include hc in
theorem density₁ {x : ℝ} {X t : ℕ} (hx : x ≤ u.a) (hX : val X ≤ x) (ht : val t ≤ u.σ x) :
    val (b.density₁ X t s) ≤ u.density u.σ x := by
  have hφ : u.φ x (u.σ x) = 1 := by
    have hz : pos (x-u.a) = 0 := max_eq_right (sub_nonpos.mpr hx)
    simp [Data.φ,ind,hx,hz,show pos (1:ℝ) = 1 by simp [pos]]
  refine le_trans ?_ (Grid.density_lower h ⟨nn _,hb.q⟩ (hs.jump₁ hb h hc hx hX ht)
    ⟨zero_le_one,hφ.ge⟩ ⟨nn _,hb.gain h ht⟩)
  rw [one_mul]
  exact dn_of (dn_of le_rfl (pos_dn val_one.le le_rfl)) (add_dn val_one.le (fl2 le_rfl))

theorem mass₀ (ht : u.trials) : val (b.mass₀ s) ≤ u.p := by
  have ha : 0 ≤ 1-val b.a/3 := by linarith only [hb.a.1,h.ab,h.bV,h.V_le]
  have hv : 0 ≤ val s.V-1 := by linarith only [hs.V,h.V.1]
  have hg := (sub_pos.mpr h.da).trans_le hb.g.2
  have hh : 0 < high := by norm_num [high]
  have hh' : 0 ≤ 1-high := by norm_num [high]
  have hk : 0.44 ≤ val 44000000 := by norm_num [val,S]
  refine le_trans ?_ (Data.contact_mass h ht ⟨nn _,hb.a.1⟩ hs.V hb.g.2)
  refine lo_of (dn_of (dn_of (sub_dn val_one.le val_c.ge hh') (p2_le _))
    (sub_dn val_one.le (ce3 le_rfl) ha)) ?_ (by positivity)
  refine up_of (up_of (add_up ?_ (up_of hk (sub_up le_rfl val_one.le) hv)) val_c.ge hh.le)
    le_rfl hg.le
  rw [twice,val_one,mul_one]

include hc in
theorem mass₁ (hd : u.densities) : val (b.mass₁ s) ≤ u.p := by
  let k := b.density₁ b.d (b.sig b.d s.M) s
  have hk : ∀ x ∈ Ioo u.d u.a, val k ≤ u.density u.σ x := by
    intro x hx
    have hl := hb.d.1.trans hx.1.le
    exact hs.density₁ hb h hc hx.2.le hl (hs.sig_first hb (le_min hl (hl.trans hx.2.le)))
  have hu : u.db-u.d ≤ val (up b.F b.gap) := by
    rw [Data.db,add_sub_cancel_left]
    exact up_of hb.t.2 hb.gap (sub_nonneg.mpr (h.da.trans h.ab).le)
  unfold Box.mass₁
  dsimp only
  split
  · rename_i hg
    have hg' := val_pos.mpr hg
    refine le_trans ?_ (Data.contact_density h hd ⟨hg',hb.g.1⟩ hu ⟨nn _,(hb.tau h).2⟩ (nn _) hk)
    refine pos_dn val_one.le (hi_of le_rfl (add_dn le_rfl (dn_of le_rfl ?_)) ?_)
    · exact (root_le _).trans (Real.sqrt_le_sqrt (dn_le _ _))
    · rw [val_add]
      exact add_pos_of_pos_of_nonneg hg' (nn _)
  exact val_zero.le.trans h.p.1.le

include hc in
theorem ratio : val (b.ratio s) ≤ u.Z := by
  have hq : b.q ≤ S := Nat.sub_le _ _
  have ht := hs.sig_first hb (le_min hb.a.1 hb.a.1)
  refine le_trans ?_ (Data.Z_lower h hc ⟨nn _,hb.q⟩ hb.a.1 ht)
  refine lo_of (add_dn (dn_le _ _) (fl6 (dn_of ?_ le_rfl)))
    (add_up val_one.ge le_rfl) (add_pos_of_pos_of_nonneg zero_lt_one (nn _))
  rw [val_sub hq,val_one]


include hc in
theorem no_contact (hd : u.densities) (ht : u.trials) : ¬b.contact s := by
  let p := max (b.mass₀ s) (b.mass₁ s)
  let x := up (S-b.t) b.G - dn b.t b.h
  let R := b.ratio s
  have hp : val p ≤ u.p := by
    rw [show p = max (b.mass₀ s) (b.mass₁ s) from rfl,val_max]
    exact max_le (hs.mass₀ hb h ht) (hs.mass₁ hb h hc hd)
  have hx : u.a-u.db ≤ val x := by
    rw [show u.a-u.db = (1-u.θ)*(u.a-u.d) - u.θ*(u.b-u.a) by unfold Data.db; ring]
    exact sub_up (up_of (sub_up val_one.ge hb.t.1) hb.g.2 (sub_nonneg.mpr h.da.le))
      (dn_of hb.t.1 hb.h.1)
  intro hbad
  rcases hbad with hbad | ⟨hR,hbad⟩
  · exact hbad.not_ge (val_le.mp ((hs.mass₀ hb h ht).trans (h.p.2.trans (sub_up val_one.ge hb.t.1))))
  have htrial := Data.Z_trial h ht ⟨nn _,hb.q⟩ ⟨nn _,hp⟩ (hs.ratio hb h hc) hb.g.2 hx
    (val_lt.mpr hR)
  have hleft : val (dn b.q (dn (dn c₀ p) (R-b.G))) ≤
      0.72 * val p * val b.q * (val R-val b.G) := by
    rw [mul_comm (0.72*val p),mul_assoc]
    exact dn_of le_rfl (dn_of (dn_of val_c₀.le le_rfl) (val_sub hR.le).le)
  have hright : 2*val R*pos (val x)^2 ≤ val (2*up R (m2 x)) := by
    rw [show pos (val x) = val x from max_eq_left (nn _),twice,mul_assoc]
    exact mul_le_mul_of_nonneg_left (up_of le_rfl (le_m2 _) (sq_nonneg _)) (by norm_num)
  exact hbad.not_ge (val_le.mp (hleft.trans (htrial.trans hright)))

end State.Bounds
end Sharp.Prices.Cert
