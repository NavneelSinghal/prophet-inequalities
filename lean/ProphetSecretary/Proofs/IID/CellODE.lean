module

public import ProphetSecretary.Proofs.IID.BellmanODE
public import ProphetSecretary.Proofs.IID.Prophet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! First-arrival comparison on a cell. In each Bellman equation the
derivative plus the rate times the current value is nondecreasing. Freeze
that quantity at the left endpoint and apply an integrating factor. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud Sharp.IID.Ranked
namespace Sharp.IID.Cell

variable {a t r c : ℝ} {y F : ℝ → ℝ}

private lemma mono (hc : ContinuousOn y (Icc 0 1))
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (F s) (Icc 0 1) s)
    (hn : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ F s) : MonotoneOn y (Icc 0 1) := by
  have H (s) (hs : s ∈ interior (Icc (0:ℝ) 1)) : HasDerivAt y (F s) s :=
    (hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun s hs => (H s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hn s (interior_subset hs)).trans_eq (H s hs).deriv.symm)

private lemma compare (hr : 0 < r) (ha : 0 ≤ a) (ht : 0 < t) (hb : a+t ≤ 1)
    (hc : ContinuousOn y (Icc 0 1))
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (F s) (Icc 0 1) s)
    (hl : ∀ s ∈ Icc a (a+t), c ≤ F s + r*y s) :
    exp (-(r*t))*y a + (t*f (r*t))*c ≤ y (a+t) := by
  let g (s : ℝ) := exp (r*(s-(a+t))) * (y s - c/r)
  have hc' : ContinuousOn g (Icc a (a+t)) :=
    (continuous_const.mul (continuous_id'.sub continuous_const)).rexp.continuousOn.mul
      ((hc.mono (Icc_subset_Icc ha hb)).sub continuousOn_const)
  have d (s : ℝ) (hs : s ∈ interior (Icc a (a+t))) :
      HasDerivAt g (exp (r*(s-(a+t))) * (F s + r*y s - c)) s := by
    have H := Icc_subset_Icc ha hb (interior_subset hs)
    have h₁ := (hd s H).hasDerivAt (mem_of_superset (mem_interior_iff_mem_nhds.mp hs)
      (Icc_subset_Icc ha hb))
    have h₂ := ((((hasDerivAt_id' s).sub_const (a+t)).const_mul r).exp).mul (h₁.sub_const (c/r))
    refine h₂.congr_deriv ?_
    field_simp
    ring
  have hm : MonotoneOn g (Icc a (a+t)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc'
      (fun s hs => (d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hl s (interior_subset hs))))
        |>.trans_eq (d s hs).deriv.symm)
  have h := le_add_of_nonneg_right (a := a) ht.le
  have H := hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold g at H
  rw [show a - (a+t) = -t by ring, mul_neg, sub_self, mul_zero, exp_zero, one_mul] at H
  rw [f,ite_eq_right (mul_pos hr ht).ne',
    show t*((1-exp (-(r*t)))/(r*t))*c = (1-exp (-(r*t)))*(c/r) by field_simp]
  linarith

private lemma max_le_gain (I : Ranked) {b u v s : ℝ} (hb : b ≤ s) (hu : u ≤ v) :
    (∫ z, max (b*I.x z) u ∂I.ranks) ≤
      (∫ z, pos (s*I.x z-v) ∂I.ranks) + I.rate*v := by
  have hi : Integrable I.x I.ranks := I.finite
  have H : Integrable (fun z => max (b*I.x z) u) I.ranks :=
    (hi.const_mul b).sup (integrable_const u)
  have he : I.rate * v = ∫ _ : ℝ, v ∂I.ranks := by
    rw [integral_const,smul_eq_mul,I.ranks_total]
  rw [he,← integral_add (Ranked.BellmanODE.gain_int I s v) (integrable_const v)]
  apply integral_mono_ae H ((Ranked.BellmanODE.gain_int I s v).add (integrable_const _))
  filter_upwards [I.higher] with z hz
  have h := mul_le_mul_of_nonneg_right hb (I.hd.trans hz.le)
  exact max_le (h.trans (sub_le_iff_le_add.mp (le_max_left _ _)))
    (hu.trans (le_add_of_nonneg_left (le_max_right _ _)))

private lemma v_mono (I : Ranked) (he : I.equations I.V I.W) :
    MonotoneOn I.V (Icc 0 1) :=
  mono (I.cont he).1 (fun s hs => (he.2.2 s hs).1)
    (fun _ _ => integral_nonneg fun _ => le_max_right _ _)

theorem v_step (I : Ranked) (he : I.equations I.V I.W) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (hb : a+t ≤ 1) :
    exp (-(I.rate*t))*I.V a + (t*f (I.rate*t))*
      (∫ z, max (I.x z) (I.V a) ∂I.ranks) ≤ I.V (a+t) := by
  refine compare I.hr ha ht hb (I.cont he).1 (fun s hs => (he.2.2 s hs).1) ?_
  intro s hs
  have hv := v_mono I he ⟨ha,hs.1.trans (hs.2.trans hb)⟩
    ⟨ha.trans hs.1,hs.2.trans hb⟩ hs.1
  simpa only [one_mul] using max_le_gain I (le_refl (1:ℝ)) hv

theorem w_step (I : Ranked) (he : I.equations I.V I.W) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (hb : a+t ≤ 1) :
    exp (-(I.rate*t))*I.W a + (t*f (I.rate*t))*
      ((∫ z, max (a*I.x z) (I.W a) ∂I.ranks) + max I.d (I.V a)) ≤ I.W (a+t) := by
  have hw : MonotoneOn I.W (Icc 0 1) :=
    mono (I.cont he).2 (fun s hs => (he.2.2 s hs).2)
      (fun _ _ => add_nonneg (integral_nonneg (fun _ => le_max_right _ _))
        (I.hd.trans (le_max_left _ _)))
  refine compare I.hr ha ht hb (I.cont he).2 (fun s hs => (he.2.2 s hs).2) ?_
  intro s hs
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha,hs.1.trans (hs.2.trans hb)⟩
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ha.trans hs.1,hs.2.trans hb⟩
  rw [add_right_comm _ (max I.d (I.V s))]
  exact add_le_add (max_le_gain I hs.1 (hw ha' hs' hs.1))
    (max_le_max le_rfl (v_mono I he ha' hs' hs.1))

end Sharp.IID.Cell
