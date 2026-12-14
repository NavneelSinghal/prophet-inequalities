module

public import ProphetSecretary.Thresholds
public import ProphetSecretary.Proofs.Games.FlowEquation
public import ProphetSecretary.Proofs.Games.FlowDeriv
public import ProphetSecretary.Proofs.Games.Restricted
public import ProphetSecretary.Proofs.Games.Pending
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spent threshold of the raised stream crosses zero at a (fix.tex).
Up to this time the affine solution lies below every stream mark. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.Fixed
open PS Flow

private theorem spent_zero (R : Game) (hb : R.bonus = 0) : R.v ∅ 0 = 0 := by
  let T := R.subset ∅ 0
  have ht : T.bounded 0 := by simp [T,Game.subset,Game.bounded,Game.intensity]
  have hl := Game.wait_le_V ht
  have hu := Game.V_upper ht
  have hj : T.J = 0 := zero_mul _
  have hb' : T.bonus = 0 := hb
  rw [hb',hj,add_zero] at hl
  rw [hb',hj,abs_zero,add_zero,add_zero] at hu
  exact le_antisymm hu hl

private theorem spent_cross {ν : Law} {l a d G B : ℝ} (hl : 0 < l)
    (ha : a ∈ Ioc (0:ℝ) 1) (hg : 0 < G) (hd : d = G*u l a)
    (h : regular (restricted d ν 1) B) (hm : ν.real univ = l)
    (hy : ∀ᵐ y ∂ν, d ≤ y) (he : G = 1 + ∫ y, y-d ∂ν) :
    ∀ s ∈ Icc (0:ℝ) 1, (restricted d ν 1).v ∅ s ≤ d ↔ s ≤ a := by
  let R := restricted d ν 1
  let v := R.v ∅
  let w := fun s => d + G*I l (s-a)
  have hc : ContinuousOn v (Icc 0 1) := Cut.continuous_v h.1 h.2.1 _
  have hv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt v (1 + gain ν (v s)) s := by
    intro s hs
    have hS : ((∅ : Finset ℕ) : Set ℕ) ⊆ R.active := by simp
    have hh := hasDerivAt_income h hS (first_equation R B h _ hS) hs
    unfold continuation at hh
    simpa [income,continuation,v,R,restricted] using hh
  have hv' : StrictMonoOn v (Icc 0 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hc
      (f' := fun s => 1 + gain ν (v s))
    · rw [interior_Icc]
      exact fun s hs => (hv s hs).hasDerivWithinAt
    · exact fun _ _ => add_pos_of_pos_of_nonneg one_pos
        (integral_nonneg (fun _ => le_max_right _ _))
  have : IsFiniteMeasure ν := ⟨h.2.2.2.1⟩
  have hi : Integrable id ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
    filter_upwards [show ∀ᵐ y ∂ν, y ∈ Ioc 0 B from h.2.2.2.2] with x hx
    simpa [abs_of_pos hx.1] using hx.2
  have hi' (x : ℝ) : Integrable (fun y => pos (y-x)) ν :=
    (hi.sub (integrable_const x)).sup (integrable_const (0:ℝ))
  have hm' : Antitone (gain ν) := fun x y hxy =>
    integral_mono (hi' y) (hi' x) fun _ => max_le_max (sub_le_sub_left hxy _) le_rfl
  have hw : ∀ s ∈ Ioo (0:ℝ) a, HasDerivAt w (1 + gain ν (w s)) s := by
    intro s hs
    have hle : w s ≤ d := by
      apply add_le_of_nonpos_right
      exact mul_nonpos_of_nonneg_of_nonpos hg.le (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (one_le_exp (mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr hl.le) (sub_nonpos.mpr hs.2.le)))) hl.le)
    have hgain : gain ν (w s) = (∫ y, y-d ∂ν) - l * (G*I l (s-a)) := by
      have hh : Integrable (fun y => y-d) ν := hi.sub (integrable_const _)
      rw [← hm,← smul_eq_mul,← integral_const,← integral_sub hh (integrable_const _)]
      unfold gain
      apply integral_congr_ae
      filter_upwards [hy] with y hy'
      rw [pos,max_eq_left (sub_nonneg.mpr (hle.trans hy'))]
      unfold w
      rw [hm]
      ring
    rw [hgain,← add_sub_assoc,← he]
    have hder := ((((((hasDerivAt_id' s).sub_const a).const_mul (-l)).exp).const_sub 1).div_const l).const_mul G
    refine (hder.const_add d).congr_deriv ?_
    unfold I
    field_simp
    ring
  have hw0 : w 0 = 0 := by
    simp only [w,I,hd,u,zero_sub,neg_mul_neg]
    ring
  have hwa : w a = d := by simp [w,I]
  have hv0 : v 0 = 0 := spent_zero R rfl
  have hc' : Continuous w := by unfold w I; fun_prop
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope (fun x => (v x - w x)^2)
    (fun x => 2 * (v x - w x) * ((1 + gain ν (v x)) - (1 + gain ν (w x)))) ha.1
    (((hc.mono (Icc_subset_Icc_right ha.2)).sub hc'.continuousOn).pow 2)
    (fun x hx => by
      simpa using ((hv x ⟨hx.1,hx.2.trans_le ha.2⟩).fun_sub (hw x hx)).fun_pow 2)
  have hle : 2 * (v t - w t) * ((1 + gain ν (v t)) - (1 + gain ν (w t))) ≤ 0 := by
    rcases le_total (v t) (w t) with htw|hwt
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr htw))
        (sub_nonneg.mpr (add_le_add_right (hm' htw) _))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sub_nonneg.mpr hwt))
        (sub_nonpos.mpr (add_le_add_right (hm' hwt) _))
  rw [ht,hw0,hv0,hwa,sub_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,
    div_le_iff₀ ha.1,zero_mul] at hle
  have hva : v a = d := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  intro s hs
  change v s ≤ d ↔ s ≤ a
  rw [← hva,hv'.le_iff_le hs (Ioc_subset_Icc_self ha)]

theorem raised_schedule {l a z G : ℝ} {ν : Law} (hl : l ∈ Icc 0.04 0.455)
    (ha : a ∈ Icc 0.5 0.64) (hz : 0 < z) (hg : 1 ≤ G) (hf : ν univ < ⊤)
    (hm : ν.real univ = l) (hy : ∀ᵐ y ∂ν, G*u l a+G*z ≤ y)
    (hb : ∃ B, ∀ᵐ y ∂ν, y ≤ B) (he : G = 1 + ∫ y, y-G*u l a ∂ν) :
    ∃ p, raised l a z G ν p := by
  let d := G*u l a
  let R := restricted d ν 1
  have hl' : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have ha' : a ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) ha.1,ha.2.trans (by norm_num)⟩
  have hg' := zero_lt_one.trans_le hg
  have hd : 0 < d := mul_pos hg' (div_pos
    (sub_pos.mpr (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (mul_pos hl' ha'.1)))) hl')
  have hy' : ∀ᵐ y ∂ν, d ≤ y :=
    hy.mono fun _ h => (le_add_of_nonneg_right (mul_pos hg' hz).le).trans h
  obtain ⟨B,hB⟩ := hb
  have hs : ∀ᵐ y ∂ν, y ∈ Ioc 0 (max d B) := by
    filter_upwards [hy',hB] with y h h'
    exact ⟨hd.trans_le h,h'.trans (le_max_right _ _)⟩
  have hr : regular R (max d B) :=
    ⟨Restricted.bounded ⟨hd.le,le_max_left _ _⟩ hf
      (hs.mono fun _ hu => Ioc_subset_Icc_self hu) zero_le_one,rfl,zero_lt_one,hf,hs⟩
  have hcross := spent_cross hl' ha' hg' rfl hr hm hy' he
  let p : Schedule := ⟨a,fun s => if s = 0 then 0 else (R.v {0} s - d)/G,
    fun s => (R.v ∅ s - d)/G⟩
  refine ⟨p,rfl,hf,hm,hy,⟨B,hB⟩,he,by simp [p],?_,?_⟩
  · simp [p,spent_zero R rfl,d]
  · intro s hs
    simp only [p,ite_eq_right hs.1.ne',mul_div_cancel₀ _ hg'.ne',d,R,add_sub_cancel,
      div_le_iff₀ hg',zero_mul,sub_nonpos,true_and]
    exact hcross _ (Ioc_subset_Icc_self hs)

end Sharp.Fixed
