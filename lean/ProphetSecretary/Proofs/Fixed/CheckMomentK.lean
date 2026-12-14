module

public import ProphetSecretary.Proofs.Fixed.CheckMomentExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The spent-price moment. Integrate first to the smaller of the clock
and the shifted threshold. The only possible truncation in the outer
integral occurs before the lower endpoint r. -/

@[expose] public section
noncomputable section
namespace Sharp.Fixed.CheckMoment
open Set MeasureTheory Real Loss intervalIntegral

variable {l a r h c x b w u : ℝ}

private def J (l a x w u : ℝ) :=
  w * pref l a (min u w) x 0 - pref l a (min u w) x 1

private theorem J_cont (hl : 0 < l) (a x : ℝ) :
    Continuous (fun z : ℝ × ℝ => J l a x z.1 z.2) := by
  have hp (j : ℕ) : Continuous (fun t => pref l a t x j) :=
    continuous_iff_continuousAt.mpr (fun t => (pref_deriv hl a x t j).continuousAt)
  exact (continuous_fst.mul ((hp 0).comp (continuous_snd.min continuous_fst))).sub
    ((hp 1).comp (continuous_snd.min continuous_fst))

private theorem J_eq (hl : 0 < l) (a x w : ℝ) (hu : 0 ≤ u) :
    J l a x (pos w) u = ∫ s in (0:ℝ)..u, pos (w-s)*(x-(affine l a).v s) := by
  let m := min u (pos w)
  have hm : 0 ≤ m := le_min hu (le_max_right _ _)
  have hmu : m ≤ u := min_le_left _ _
  have hv : Continuous (fun s => x-(affine l a).v s) := by
    exact continuous_const.sub (continuous_iff_continuousAt.mpr fun t => (Linear.v_deriv hl a t).continuousAt)
  have hi : Continuous (fun s => pos (w-s)*(x-(affine l a).v s)) :=
    ((continuous_const.sub continuous_id').sup continuous_const).mul hv
  rw [← integral_add_adjacent_intervals (hi.intervalIntegrable 0 m)
    (hi.intervalIntegrable m u)]
  have he : (∫ s in m..u, pos (w-s)*(x-(affine l a).v s)) = 0 := by
    rcases le_total u (pos w) with h|h
    · simp [m,min_eq_left h]
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le hmu]
    intro s hs
    have hh : w ≤ s := (le_max_left _ _).trans ((min_eq_right h).ge.trans hs.1)
    dsimp only
    rw [pos,max_eq_right (sub_nonpos.mpr hh),zero_mul]
  rw [he,add_zero,J,pref_eq hl,pref_eq hl,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      (f:=fun s => pos w * (s^0 * (x-(affine l a).v s)))
      (g:=fun s => s^1 * (x-(affine l a).v s))
      ((continuous_const.mul ((continuous_id'.pow 0).mul hv)).intervalIntegrable _ _)
      (((continuous_id'.pow 1).mul hv).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hm]
  intro s hs
  have hw : pos (w-s) = pos w-s := by
    have hs' : s ≤ pos w := hs.2.trans (min_le_right _ _)
    rcases le_total 0 w with h|h
    · rw [show pos w = w from max_eq_left h] at hs' ⊢
      exact max_eq_left (sub_nonneg.mpr hs')
    rw [show pos w = 0 from max_eq_right h] at hs' ⊢
    rw [le_antisymm hs' hs.1,sub_zero,sub_zero]
    exact max_eq_right h
  dsimp only
  rw [hw]
  ring

private theorem J_full (l a x : ℝ) (hu : w ≤ u) :
    J l a x w u = psi l a x w := by rw [J,min_eq_right hu,psi]

private theorem prefix_deriv (hl : 0 < l) (a x w t : ℝ) :
    HasDerivAt (fun v => w*psi l a x v - (v*pref l a v x 1 - pref l a v x 2))
      (w*pref l a t x 0 - pref l a t x 1) t := by
  have h := pref_deriv hl a x t
  convert ((((hasDerivAt_id' t).fun_mul (h 0)).fun_sub (h 1)).const_mul w).fun_sub
    (((hasDerivAt_id' t).fun_mul (h 1)).fun_sub (h 2)) using 1
  all_goals first | rfl | ring

private theorem psi2_deriv (hl : 0 < l) (a x t : ℝ) :
    HasDerivAt (psi2 l a x) (psi l a x t) t := by
  have h := pref_deriv hl a x t
  convert ((((hasDerivAt_pow 2 t).fun_mul (h 0)).fun_add (h 2)).div_const 2).fun_sub
    ((hasDerivAt_id' t).fun_mul (h 1)) using 1
  all_goals first | rfl | (unfold psi; ring)

private theorem early (hl : 0 < l) (a x : ℝ) (hw : w ≤ r) {b : ℝ} :
    (∫ u in b..max r b, J l a x w u) =
      pos (r-b)*psi l a x w -
      (if b < w then
        (w+b)*(pref l a w x 1 - pref l a b x 1) -
        w*b*(pref l a w x 0 - pref l a b x 0) -
        (pref l a w x 2 - pref l a b x 2)
      else 0) := by
  rcases le_total r b with h|h
  · simp [max_eq_right h,pos,max_eq_right (sub_nonpos.mpr h),not_lt.mpr (hw.trans h)]
  rw [max_eq_left h,pos,max_eq_left (sub_nonneg.mpr h)]
  have he {t : ℝ} (ht : w ≤ t) (ht' : t ≤ r) :
      (∫ u in t..r, J l a x w u) = (r-t)*psi l a x w := by
    refine (intervalIntegral.integral_congr (g:=fun _ => psi l a x w) ?_).trans ?_
    · rw [uIcc_of_le ht']
      exact fun _ hu => J_full _ _ _ (ht.trans hu.1)
    rw [intervalIntegral.integral_const,smul_eq_mul]
  split
  next hb =>
    have hi : Continuous (J l a x w) := (J_cont hl a x).comp (continuous_const.prodMk continuous_id')
    rw [← integral_add_adjacent_intervals (hi.intervalIntegrable b w) (hi.intervalIntegrable w r),
      he le_rfl hw]
    have hj : (∫ u in b..w, J l a x w u) =
        ∫ u in b..w, w*pref l a u x 0 - pref l a u x 1 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb.le]
      intro u hu
      rw [J,min_eq_left hu.2]
    have hp (j : ℕ) : Continuous (fun t => pref l a t x j) :=
      continuous_iff_continuousAt.mpr (fun t => (pref_deriv hl a x t j).continuousAt)
    rw [hj,integral_eq_sub_of_hasDerivAt (fun t _ => prefix_deriv hl a x w t)
      (((continuous_const.mul (hp 0)).sub (hp 1)).intervalIntegrable _ _)]
    unfold psi
    ring
  next hb => rw [he (le_of_not_gt hb) h,sub_zero]

private theorem middle (hl : 0 < l) (a x c : ℝ) (hh : b ≤ h) :
    (∫ u in b..h, psi l a x (pos (u-c))) =
    psi2 l a x (pos (h-c)) - psi2 l a x (pos (b-c)) := by
  have hp (j : ℕ) : Continuous (fun t => pref l a t x j) :=
    continuous_iff_continuousAt.mpr (fun t => (pref_deriv hl a x t j).continuousAt)
  have hi : Continuous (psi l a x) := (continuous_id'.mul (hp 0)).sub (hp 1)
  have hj : Continuous (fun u => psi l a x (pos (u-c))) :=
    hi.comp ((continuous_id'.sub continuous_const).sup continuous_const)
  have hy {z : ℝ} (hz : b ≤ z) (hc : z ≤ c) :
      (∫ u in b..z, psi l a x (pos (u-c))) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le hz]
    intro u hu
    simp [pos,max_eq_right (sub_nonpos.mpr (hu.2.trans hc)),psi,pref_zero]
  have hz {z : ℝ} (hc : c ≤ z) (hz : z ≤ h) :
      (∫ u in z..h, psi l a x (pos (u-c))) =
        psi2 l a x (h-c) - psi2 l a x (z-c) := by
    refine (intervalIntegral.integral_congr (g:=fun u => psi l a x (u-c)) ?_).trans ?_
    · rw [uIcc_of_le hz]
      intro u hu
      dsimp only
      rw [pos,max_eq_left (sub_nonneg.mpr (hc.trans hu.1))]
    rw [integral_comp_sub_right,integral_eq_sub_of_hasDerivAt
      (fun t _ => psi2_deriv hl a x t) (hi.intervalIntegrable _ _)]
  rcases le_total h c with hc|hc
  · rw [hy hh hc,pos,max_eq_right (sub_nonpos.mpr hc),pos,
      max_eq_right (sub_nonpos.mpr (hh.trans hc)),sub_self]
  rw [show pos (h-c) = h-c from max_eq_left (sub_nonneg.mpr hc)]
  rcases le_total c b with hb|hb
  · rw [hz hb hh,pos,max_eq_left (sub_nonneg.mpr hb)]
  rw [← integral_add_adjacent_intervals (hj.intervalIntegrable b c) (hj.intervalIntegrable c h),
    hy hb le_rfl,hz le_rfl hc,zero_add,sub_self,pos,max_eq_right (sub_nonpos.mpr hb)]

theorem K_eq (hl : 0 < l) (_ha : 0 < a) (hr : r ∈ unit) (hh : h ∈ Icc r 1)
    (hc : 0 ≤ c) (x : ℝ) (hb : b ∈ unit) :
    K l a r h c x b = ∫ u in b..1, ∫ s in (0:ℝ)..u,
      pos (max r (min h u) - s - c) * (x-(affine l a).v s) := by
  let f (u : ℝ) := J l a x (pos (max r (min h u) - c)) u
  have hf : Continuous f :=
    (J_cont hl a x).comp (show Continuous (fun u => (pos (max r (min h u)-c),u)) by
      unfold pos; fun_prop)
  have he : K l a r h c x b = ∫ u in b..1, f u := by
    have hlater {z : ℝ} (hz : h ≤ z) (hz' : z ≤ 1) :
        (∫ u in z..1, f u) = (1-z)*psi l a x (pos (h-c)) := by
      refine (intervalIntegral.integral_congr (g:=fun _ => psi l a x (pos (h-c))) ?_).trans ?_
      · rw [uIcc_of_le hz']
        intro u hu
        unfold f
        rw [min_eq_left (hz.trans hu.1),max_eq_right hh.1]
        exact J_full _ _ _ (max_le ((sub_le_self _ hc).trans (hz.trans hu.1))
          (hr.1.trans (hh.1.trans (hz.trans hu.1))))
      rw [intervalIntegral.integral_const,smul_eq_mul]
    unfold K
    dsimp only
    split
    next ht => exact (hlater ht hb.2).symm
    next ht =>
      have hm := max_le hh.1 (le_of_not_ge ht)
      have h₁ : (∫ u in b..max r b, f u) =
          ∫ u in b..max r b, J l a x (pos (r-c)) u := by
        rcases le_total r b with h'|h'
        · simp [max_eq_right h']
        rw [max_eq_left h']
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h']
        intro u hu
        unfold f
        rw [max_eq_left ((min_le_right _ _).trans hu.2)]
      have h₂ : (∫ u in max r b..h, f u) =
          ∫ u in max r b..h, psi l a x (pos (u-c)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hm]
        intro u hu
        have hru := (le_max_left _ _).trans hu.1
        unfold f
        rw [min_eq_right hu.2,max_eq_right hru]
        exact J_full _ _ _ (max_le (sub_le_self _ hc) (hr.1.trans hru))
      have hw : pos (r-c) ≤ r := max_le (sub_le_self _ hc) hr.1
      rw [← integral_add_adjacent_intervals (hf.intervalIntegrable b h)
        (hf.intervalIntegrable h 1),hlater le_rfl hh.2,
        ← integral_add_adjacent_intervals (hf.intervalIntegrable b (max r b))
          (hf.intervalIntegrable (max r b) h),h₁,h₂,early hl a x hw,middle hl a x c hm]
      ring
  rw [he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hb.2]
  intro u hu
  unfold f
  rw [J_eq hl a x _ (hb.1.trans hu.1)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [sub_right_comm]

end Sharp.Fixed.CheckMoment
