module

public import ProphetSecretary.Proofs.FO.SmallChord

/-! The two optimizers in free-order.tex:785–824. We use the last point of
each level set of T so that the open upper tail has exactly the desired mass. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small
open Arrival
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n} {t r : ℝ}

def tail (μ : Law) (F : ℝ → ℝ) (t : ℝ) := μ.real {x | t < F x}

def slope (X : Family n) (a : Fin n → ℝ) (r : ℝ) := ∑ i, a i*πwin X i (a i*r)

lemma intercept (X : Family n) (a : Fin n → ℝ) (r : ℝ) :
    T X a r = curve X a r - r*slope X a r := by
  unfold T curve slope
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma majorant (hX : Regular X) (_ha : Speeds a) (r w : ℝ) :
    curve X a w ≤ T X a r + w*slope X a r := by
  rw [intercept]
  suffices curve X a w - curve X a r ≤ (w-r)*slope X a r by linarith
  unfold curve slope
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := pi_cont hX i
  rw [Cᵢ, Cᵢ, intervalIntegral.integral_interval_sub_left
    (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  rcases le_total (a i*r) (a i*w) with h | h
  · apply le_trans (intervalIntegral.integral_mono_on h (hi.intervalIntegrable _ _)
      intervalIntegrable_const (fun x hx => pi_anti hX i hx.1))
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  · rw [intervalIntegral.integral_symm]
    apply le_trans (neg_le_neg (intervalIntegral.integral_mono_on h intervalIntegrable_const
      (hi.intervalIntegrable _ _) (fun x hx => pi_anti hX i hx.2)))
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)

lemma upper_dual (hX : Regular X) (ha : Speeds a) (ht : T X a r ≤ t) :
    dual (curve X a) t ≤ slope X a r := by
  apply ciSup_le
  intro z
  rw [div_le_iff₀ z.property]
  linarith [majorant hX ha r z]

lemma T_mono (hX : Regular X) (ha : Speeds a) : MonotoneOn (T X a) (Ici 0) := by
  have := dT_finite hX ha
  intro x hx y hy hxy
  rw [← cum_T hX ha hx,← cum_T hX ha hy]
  exact measureReal_mono (Icc_subset_Icc_right hxy)

lemma optimize (hX : Regular X) (ha : Speeds a) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ r, dual (curve X a) t = slope X a r ∧
      ∀ i, tail (dropLaw X a i) (T X a) t = πwin X i (a i*r) := by
  let R := ∑ i, 1/a i
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => one_div_nonneg.mpr (ha.1 i).le
  have hRi (i : Fin n) : 1/a i ≤ R :=
    Finset.single_le_sum (f := fun i => 1/a i)
      (fun j _ => one_div_nonneg.mpr (ha.1 j).le) (Finset.mem_univ i)
  have he (r : ℝ) (_hr : 0 ≤ r) (_hr' : r ≤ R)
      (heq : ∀ x ∈ Icc 0 R, t < T X a x ↔ r < x) (i : Fin n) :
      tail (dropLaw X a i) (T X a) t = πwin X i (a i*r) := by
    rw [← drop_tail hX ha]
    apply measureReal_congr
    filter_upwards [drop_support hX ha i] with x hx
    exact (heq x ⟨hx.1,hx.2.trans (hRi i)⟩)
  rcases le_total (T X a R) t with h | h
  · refine ⟨R,le_antisymm (upper_dual hX ha h) ?_,he R hR le_rfl ?_⟩
    · have hzero : slope X a R = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hh : 1 ≤ a i*R := by rw [mul_comm]; exact (div_le_iff₀ (ha.1 i)).mp (hRi i)
        simp [πwin,hh,show ¬ a i*R ≤ 0 by linarith]
      rw [hzero]
      by_contra! hneg
      let z := 2 / (-dual (curve X a) t)
      have hz : 0 < z := div_pos (by norm_num) (neg_pos.mpr hneg)
      have hz' : dual (curve X a) t*z = -2 := by unfold z; field_simp [hneg.ne]
      have htrial : (curve X a z-t)/z ≤ dual (curve X a) t :=
        le_ciSup (Loss.dual_bdd (fun _ hx => Loss.curve_le hX ha hx.le) ht.1.le) ⟨z,hz⟩
      have hn : 0 ≤ slope X a z := Finset.sum_nonneg
        fun i _ => mul_nonneg (ha.1 i).le (pi_mem hX i _).1
      have hm := (T_mem hX ha hz.le).1
      rw [intercept] at hm
      linarith [(div_le_iff₀ hz).mp htrial, ht.2,mul_nonneg hz.le hn]
    · intro x hx
      exact iff_of_false ((T_mono hX ha hx.1 hR hx.2).trans h).not_gt hx.2.not_gt
  · have h0 : T X a 0 = 0 := by simp [T,Cᵢ]
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hR (Choice.T_cont hX a).continuousOn
      (show t ∈ Icc (T X a 0) (T X a R) from ⟨h0.trans_le ht.1.le,h⟩)
    let s := Icc 0 R ∩ (T X a) ⁻¹' {t}
    have hs : IsCompact s := isCompact_Icc.inter_right
      (isClosed_singleton.preimage (Choice.T_cont hX a))
    obtain ⟨r,⟨hr,hrt⟩,hmax⟩ := hs.exists_isMaxOn ⟨y,hy,hy'⟩ continuousOn_id
    change T X a r = t at hrt
    have hr' : 0 < r := ht.1.trans_le (hrt.symm.trans_le (Loss.T_le hX ha hr.1))
    refine ⟨r,le_antisymm (upper_dual hX ha hrt.le) ?_,he r hr.1 hr.2 ?_⟩
    · apply le_trans _ (le_ciSup (Loss.dual_bdd (fun _ hx => Loss.curve_le hX ha hx.le) ht.1.le)
        ⟨r,hr'⟩)
      change slope X a r ≤ (curve X a r - t)/r
      rw [le_div_iff₀ hr']
      linarith [intercept X a r]
    · intro x hx
      constructor
      · intro hx'
        exact lt_of_not_ge fun hxr => hx'.not_ge ((T_mono hX ha hx.1 hr.1 hxr).trans hrt.le)
      · intro hxr
        refine lt_of_le_of_ne (hrt.symm.trans_le (T_mono hX ha hr.1 hx.1 hxr.le)) ?_
        intro hxt
        exact hxr.not_ge (hmax (a := x) ⟨hx,hxt.symm⟩)

lemma dual_curve (hX : Regular X) (ha : Speeds a) (ht : t ∈ Ioo (0:ℝ) 1) :
    dual (curve X a) t = ∑ i, a i*tail (dropLaw X a i) (T X a) t := by
  obtain ⟨r,he,ht'⟩ := optimize hX ha ht
  simp only [he,slope,ht']

lemma dual_lim_eq (hr : 0 < r) : dual (fun x => 1-exp (-x)) (t₀ r) = exp (-r) := by
  refine le_antisymm (ciSup_le ?_) (Loss.dual_lim hr)
  intro z
  rw [div_le_iff₀ z.property]
  unfold t₀
  linarith [Loss.nonneg_loss r z]

end Sharp.FO.Small
