module

public import ProphetSecretary.Proofs.Games.MassCheck
import Mathlib.Tactic.Linarith

/-! Translate the scalar hypotheses of the mass assertion into the box
tests. The proof of grid_checked is isolated so editing these estimates
does not rerun the finite computation. -/
@[expose] public section
noncomputable section
namespace Sharp.PS.Mass
open Sharp.Prices.Cert Real Set

private theorem val_rate : val 72300000 = 0.723 := by norm_num [val,S]
private theorem val_scale : val 45000000 = 0.45 := by norm_num [val,S]

theorem cap_upper {q : ℝ} {x : ℕ} (hx : val x ≤ q) (hq : q ≤ 1) :
    cap q ≤ val (capUpper x) := by
  have h : 2-q ≤ val (2*S-x) := sub_up (by rw [twice,val_one,mul_one]) hx
  exact hi_of (up_of val_rate.ge h (by linarith)) (by norm_num [val,S])
    (by norm_num [val,S])

private theorem lower_log {q : ℝ} {y : ℕ} (hq : q ∈ Ioc 0 1) (hy : q ≤ val y) :
    val (logLower (S-y)) ≤ -log q := by
  have hw := sub_dn val_one.le hy (sub_nonneg.mpr hq.2)
  simpa only [sub_sub_cancel] using log_lower hw (by linarith [hq.1])

private theorem gamma_upper {q t : ℝ} {x r : ℕ} (hq : q ≤ 1) (hx : val x ≤ q)
    (ht : t ∈ Icc (val r) 1) (hr : 0 < r) :
    Γ (cap q) t ≤ val (S+up (capUpper x) (logUpper (S-r))) := by
  have hr' := val_le.mp (ht.1.trans (ht.2.trans val_one.ge))
  have hl : val (S-r) < 1 := by rw [val_sub hr',val_one]; linarith [val_pos.mpr hr]
  have hw := log_upper (sub_up val_one.ge ht.1) hl
  rw [sub_sub_cancel] at hw
  rw [Γ,one_div,log_inv]
  exact add_up val_one.ge (up_of (cap_upper hx hq) hw
    (neg_nonneg.mpr (log_nonpos ((nn _).trans ht.1) ht.2)))

private theorem cut_lower {q t u : ℝ} {x r a : ℕ} (hq : q ≤ 1) (hx : val x ≤ q)
    (ht : t ∈ Icc (val r) 1) (ha : val a ≤ u) :
    val (min S (a-up (capUpper x) (S-r))) ≤ cutoff u (cap q) t := by
  rw [val_min,val_one,cutoff]
  exact min_le_min le_rfl (pos_dn ha
    (up_of (cap_upper hx hq) (sub_up val_one.ge ht.1) (sub_nonneg.mpr ht.2)))

set_option maxHeartbeats 800000 in
private theorem terms_false {q t u d p g α R : ℝ} {x y r s a b D : ℕ}
    (h₁ : t ∈ Icc q 1) (h₂ : d < u)
    (hp : p ∈ Icc 0 (0.45*q)) (hg : g ∈ Icc 0.72 0.723)
    (hα : 0 ≤ α) (hR : R ∈ Icc 0 (g*p*t))
    (hf : 1-g + (t-q)*R ≤ α) (hbefore : g*p*t - 2*p^2*(u-d)^2 ≤ R)
    (hel : α * B u (cap q) t ≤ R) (hgain : α * I u (cap q) t ≤ (u-d)*g*p*t)
    (hq : q ∈ Icc (val x) (val y)) (ht : t ∈ Icc (val r) (val s))
    (hu : u ∈ Icc (val a) (val b)) (hd : val D ≤ d) (hr : 0 < r)
    (pass : terms x y r s a b D = true) : False := by
  let V := capUpper x
  let P := up 45000000 y
  let T := up (up 72300000 P) s
  let E := 2*m2 (up P (b-D))
  let Y := lowerB (min S (a-up V (S-r)))
  let J := lowerI a (S+up V (logUpper (S-r)))
  let H := factor (r-y) T E Y
  have htest : T ≤ 18000000 ∧ (T < dn H Y ∨ up T (b-D) < dn H J) := by
    simpa only [terms,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using pass
  have hq₀ : 0 ≤ q := (nn _).trans hq.1
  have hq₁ : q ≤ 1 := h₁.1.trans h₁.2
  have hP : p ≤ val P := hp.2.trans (up_of val_scale.ge hq.2 hq₀)
  have hT : g*p*t ≤ val T := up_of (up_of (hg.2.trans val_rate.ge) hP hp.1)
    ht.2 (hq₀.trans h₁.1)
  have hG := sub_pos.mpr h₂
  have hD := sub_up hu.2 hd
  have hE : 2*p^2*(u-d)^2 ≤ val E := by
    rw [mul_assoc,← mul_pow]
    exact double_up (m2_of (up_of hP hD hG.le) (mul_nonneg hp.1 hG.le))
  have hB : B u (cap q) t ∈ Icc (val Y) (1/2) := by
    refine ⟨lowerB_le (cut_lower hq₁ hq.1 ⟨ht.1,h₁.2⟩ hu.1),?_⟩
    unfold B
    linarith only [sq_nonneg (cutoff u (cap q) t - 1)]
  have hI : val J ≤ I u (cap q) t :=
    lowerI_le hu.1 (gamma_upper hq₁ hq.1 ⟨ht.1,h₁.2⟩ hr)
  have hX : t-q ∈ Icc (val (r-y)) 1 :=
    ⟨sub_dn ht.1 hq.2 (sub_nonneg.mpr h₁.1),(sub_le_self _ hq₀).trans h₁.2⟩
  have hlim : val T ≤ 0.18 :=
    (val_le.mpr htest.1).trans (by norm_num [val,S])
  have hres := ratio_le ⟨hR.1.trans hR.2,hT⟩ hlim hE hX hα hR
    (by linarith only [hf,hg.2]) hbefore hB hI hel (G:=u-d)
    (by simpa only [mul_assoc] using hgain) hG.le
  rcases htest.2 with he | he
  · exact (val_lt.mpr he).not_ge ((dn_le H Y).trans hres.1)
  · refine (val_lt.mpr he).not_ge ((dn_le H J).trans (hres.2.trans ?_))
    rw [mul_comm]
    exact up_of le_rfl hD hG.le

theorem exclusion_verified : Exclusion := by
  intro q t u d p g α R h₀ h₁ hd hu hp hg hα hR hf hbefore hel hgain himp
  have hq : q ∈ Icc (val 25000000) (val 52205000) := by
    norm_num [val,S] at h₀ ⊢
    exact h₀
  have ht : t ∈ Icc (val 25000000) (val 100000000) :=
    ⟨hq.1.trans h₁.1,h₁.2.trans val_one.ge⟩
  have ha : u ∈ Icc (val 18000000) (val 261100000) := by
    constructor
    · norm_num [val,S]
      linarith only [hd.1,hd.2,h₀.1]
    · refine hu.trans ?_
      unfold cap
      norm_num [val,S]
      linarith only [h₀.1]
  refine cover_sound ?_ hq ht ha grid_checked
  intro x y r s a b hxy hrs hab htst
  have hD := improve_le himp hxy.1 (lower_log ⟨by linarith [h₀.1],h₁.1.trans h₁.2⟩ hxy.2)
    hab.1 hd.1 4
  simp only [exclude,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htst
  rcases htst with (h|h)|h
  · exact (val_lt.mpr h).not_ge ((hxy.1.trans h₁.1).trans hrs.2)
  · exact hd.2.not_ge ((hab.2.trans (val_le.mpr h)).trans hD)
  · exact terms_false h₁ hd.2 hp hg hα.1 hR hf hbefore hel hgain hxy hrs hab hD
      h.1 h.2

end Sharp.PS.Mass
