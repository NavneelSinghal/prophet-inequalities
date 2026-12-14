module

public import ProphetSecretary.Proofs.Fixed.NumericalEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Locating the original cutoff in fix.tex:909–1004. The tangent line
to exp is enough at the lower endpoint. At the upper endpoint we compare
the two bounds on the excess at their common intersection. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Fixed

variable {l d H G : ℝ}

private theorem lower_cutoff (hl : l ∈ Icc 0.04 0.65) (hd : 0.72*exp (-l) ≤ d)
    (hh : H ∈ Icc 0 (Hcap l d)) (hg : G ∈ Icc 1 (1+l*H)) :
    G*u l 0.1 ≤ d := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have hq : 0.35 ≤ exp (-l) := by linarith [add_one_le_exp (-l),hl.2]
  have hd' : 0.252 ≤ d := by linarith
  have hH : H ≤ 1.5 := by
    refine hh.2.trans ?_
    unfold Hcap success
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hG : G ≤ 2 := by
    linarith only [hg.2,mul_le_mul hl.2 hH hh.1 (by norm_num)]
  have hu : u l 0.1 ≤ 0.12 := by
    rw [u,div_le_iff₀ hp]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(l*0.1)))
      (show 0 ≤ 1+0.12*l by linarith)
    have hx : 1 ≤ (1+0.12*l)*exp (-(l*0.1)) := by
      exact le_trans (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hl.2)]) he
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hx
    linarith
  exact (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hg.1)).trans (by linarith)

private theorem upper_cutoff (hl : l ∈ Icc 0.04 0.65) (hh : H ∈ Icc 0 (Hcap l d))
    (hb : d ≤ (1+odds l/2)*(log (1+0.723*l)/l) +
      min (odds l*H) (exp l*(G-1))) : d ≤ G*u l 0.9 := by
  let v := u l 0.9
  let b := (1+odds l/2)*(log (1+0.723*l)/l)
  let Hc := (0.723-0.277*v)/(1-0.723*success l+0.277*v*success l)
  let m := 1+success l*Hc
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have hv : 0 < v := div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))) hp
  have hs : 0 ≤ success l := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))
  have hs' : success l ≤ 1 := sub_le_self _ (exp_pos _).le
  have hT : 0 ≤ odds l := sub_nonneg.mpr (one_le_exp hp.le)
  have he : exp l * success l = odds l := by
    rw [success,odds,mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero]
  have hv' : v < exp l := (Cutoff.verified_endpoints l hl).1
  have gap : 0.1 < v*m - odds l*Hc - b := (Cutoff.verified_endpoints l hl).2
  by_contra! h
  change G*v < d at h
  rcases le_total d (v*m) with hx|hx
  · have hG : G < m := lt_of_mul_lt_mul_right (show G*v < m*v by
      rw [mul_comm m]; exact h.trans_le hx) hv.le
    have hm : exp l*(m-1) = odds l*Hc := by
      rw [show m-1 = success l*Hc by unfold m; ring,← mul_assoc,he]
    have hb' : d ≤ b + exp l*(G-1) := hb.trans (add_le_add le_rfl (min_le_right _ _))
    linarith only [h,gap,hm,hb',mul_nonneg (sub_nonneg.mpr hv'.le) (sub_nonneg.mpr hG.le)]
  · have hd₀ : 0 < 1-0.723*success l := by linarith
    have hd₁ : 0 < 1-0.723*success l+0.277*v*success l :=
      add_pos_of_pos_of_nonneg hd₀ (mul_nonneg (by linarith) hs)
    have hm : Hc*(1-0.723*success l+0.277*v*success l) = 0.723-0.277*v :=
      div_mul_cancel₀ _ hd₁.ne'
    have hH : H ≤ Hc := by
      refine hh.2.trans ?_
      rw [Hcap,div_le_iff₀ hd₀]
      unfold m at hx
      linarith only [hm,hx]
    have hb' : d ≤ b + odds l*H := hb.trans (add_le_add le_rfl (min_le_left _ _))
    linarith only [hb',gap,hx,mul_le_mul_of_nonneg_left hH hT]

theorem raw_scalar (hl : l ∈ Icc 0.04 0.65) (hd : 0.72*exp (-l) ≤ d)
    (hh : H ∈ Icc 0 (Hcap l d)) (hg : G ∈ Icc 1 (1+l*H))
    (hb : d ≤ (1+odds l/2)*(log (1+0.723*l)/l) + min (odds l*H) (exp l*(G-1))) :
    ∃ a ∈ Icc (0.1:ℝ) 0.9, d = G*u l a := by
  have hc : Continuous (fun a => G*u l a) := by unfold u; fun_prop
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (0.1:ℝ) ≤ 0.9)
    hc.continuousOn ⟨lower_cutoff hl hd hh hg,upper_cutoff hl hh hb⟩
  exact ⟨a,ha,he.symm⟩

end Sharp.Fixed
