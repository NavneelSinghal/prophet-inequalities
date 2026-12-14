module

public import ProphetSecretary.Proofs.IID.AdmissionData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common cutoff of iid/lower-bound.tex:80–102. We invert the admission
time on the closed interval of active ranks and extend the inverse constantly
after the last admission. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Common
open Admission

def k (g z : ℝ) := 1-g+g*(1+z)*exp (-z)
def φ (g z : ℝ) := g / ((1-g)*exp z + g*(1+z))
def θ (g v : ℝ) := ∫ z in (0:ℝ)..v, φ g z
def A (g l : ℝ) := k g l * exp (-l*(1-θ g l))
def h (g l : ℝ) := 1 - log (1+l*(g*exp (-l)/A g l))/l

variable {g l z : ℝ}

theorem k_pos (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) : 0 < k g z := by
  unfold k
  have := sub_pos.mpr hg.2
  have := hg.1
  positivity

theorem kφ (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) :
    k g z * φ g z = g * exp (-z) := by
  have hd : (1-g)*exp z + g*(1+z) > 0 := by
    have := sub_pos.mpr hg.2
    have := hg.1
    positivity
  unfold k φ
  rw [← mul_div_assoc, div_eq_iff hd.ne', exp_neg]
  field_simp

theorem φ_pos (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) : 0 < φ g z := by
  have := sub_pos.mpr hg.2
  have := hg.1
  unfold φ
  positivity

theorem φ_cont (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) : ContinuousAt (φ g) z := by
  unfold φ
  refine continuousAt_const.div (by fun_prop) ?_
  have := sub_pos.mpr hg.2
  have := hg.1
  positivity

theorem θ_deriv (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) :
    HasDerivAt (θ g) (φ g z) z := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (φ_cont hg hz)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz]
    exact fun _ hx => (φ_cont hg hx.1).continuousWithinAt
  · exact (show Measurable (φ g) by unfold φ; fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter

theorem θ_mono (hg : g ∈ Ioo (0:ℝ) 1) : StrictMonoOn (θ g) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx =>
    (θ_deriv hg hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h0 : 0 ≤ x := interior_subset hx
  rw [(θ_deriv hg h0).deriv]
  exact φ_pos hg h0

@[simp] theorem θ_zero (g : ℝ) : θ g 0 = 0 := by simp [θ]

theorem θ_nn (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) : 0 ≤ θ g z :=
  (θ_zero g) ▸ (θ_mono hg).monotoneOn (mem_Ici.mpr le_rfl) hz hz

structure Cut (g l : ℝ) (b : ℝ → ℝ) : Prop where
  cont : Continuous b
  mem : ∀ t, b t ∈ Icc 0 l
  inv : ∀ v ∈ Icc 0 l, b (θ g v) = v
  admit : ∀ t ≥ 0, ∀ v ∈ Icc 0 l, (v ≤ b t ↔ θ g v ≤ t)

theorem cut_exists (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ l) : ∃ b, Cut g l b := by
  have hT := θ_nn hg hl
  have hθ (v : ℝ) (hv : v ∈ Icc 0 l) : θ g v ∈ Icc 0 (θ g l) :=
    ⟨θ_nn hg hv.1, (θ_mono hg).monotoneOn hv.1 hl hv.2⟩
  let f : Icc (0:ℝ) l → Icc (0:ℝ) (θ g l) := fun v => ⟨θ g v, hθ _ v.2⟩
  have hm : StrictMono f := fun u v huv => θ_mono hg u.2.1 v.2.1 huv
  have hs : Function.Surjective f := by
    intro t
    have hc : ContinuousOn (θ g) (Icc 0 l) :=
      fun x hx => (θ_deriv hg hx.1).continuousAt.continuousWithinAt
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hl hc
      (show t.val ∈ Icc (θ g 0) (θ g l) by rw [θ_zero]; exact t.2)
    exact ⟨⟨v,hv⟩, Subtype.ext he⟩
  let e := StrictMono.orderIsoOfSurjective f hm hs
  let b := fun t => (e.symm (projIcc 0 (θ g l) hT t)).val
  refine ⟨b, continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc),
    fun t => (e.symm _).2, ?_, ?_⟩
  · intro v hv
    unfold b
    rw [projIcc_of_mem hT (hθ v hv)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)
  · intro t ht v hv
    change (⟨v,hv⟩ : Icc (0:ℝ) l) ≤ e.symm (projIcc _ _ _ t) ↔ _
    rw [← e.le_iff_le, e.apply_symm_apply]
    rcases le_total t (θ g l) with ht'|ht'
    · rw [projIcc_of_mem hT ⟨ht,ht'⟩]
      rfl
    · rw [projIcc_of_right_le hT ht']
      exact iff_of_true (hθ v hv).2 ((hθ v hv).2.trans ht')


variable {b : ℝ → ℝ}
def rule (g l : ℝ) (b : ℝ → ℝ) : Admission.Rule := ⟨b, b, h g l⟩

private theorem substitute (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z)
    {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ x in (0:ℝ)..θ g z, w x) = ∫ x in (0:ℝ)..z, w (θ g x) * φ g x := by
  have hd : ∀ x ∈ uIcc 0 z, HasDerivAt (θ g) (φ g x) x := by
    rw [uIcc_of_le hz]
    exact fun _ hx => θ_deriv hg hx.1
  have hc : ContinuousOn (φ g) (uIcc 0 z) := by
    rw [uIcc_of_le hz]
    exact fun _ hx => (φ_cont hg hx.1).continuousWithinAt
  have e := intervalIntegral.integral_comp_mul_deriv hd hc hw
  rw [θ_zero] at e
  exact e.symm

private theorem logk_deriv (hg : g ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) :
    HasDerivAt (fun x => -log (k g x)) (z*φ g z) z := by
  have hd : HasDerivAt (k g) (-z*(g*exp (-z))) z := by
    have d := hasDerivAt_id' z
    have e := (((d.const_add 1).const_mul g).mul d.neg.exp).const_add (1-g)
    convert e using 1
    · rfl
    simp only [Pi.neg_apply]
    ring
  have hk := k_pos hg hz
  have he := (hd.log hk.ne').neg
  rw [← kφ hg hz] at he
  convert he using 1
  field_simp

theorem Cut.Φθ (hb : Cut g l b) (hg : g ∈ Ioo (0:ℝ) 1) (hz : z ∈ Icc 0 l) :
    (rule g l b).Φ (θ g z) = k g z := by
  change exp (-(∫ x in (0:ℝ)..θ g z, b x)) = _
  rw [substitute hg hz.1 hb.cont]
  have hi : IntervalIntegrable (fun x => b (θ g x)*φ g x) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1]
    exact fun x hx => ((hb.cont.continuousAt.comp (θ_deriv hg hx.1).continuousAt).mul
      (φ_cont hg hx.1)).continuousWithinAt
  have hd : ∀ x ∈ uIcc 0 z,
      HasDerivAt (fun x => -log (k g x)) (b (θ g x)*φ g x) x := by
    rw [uIcc_of_le hz.1]
    intro x hx
    rw [hb.inv _ ⟨hx.1,hx.2.trans hz.2⟩]
    exact logk_deriv hg hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hk : k g 0 = 1 := by simp [k]
  rw [hk, log_one, neg_zero, sub_zero, neg_neg, exp_log (k_pos hg hz.1)]

theorem Cut.Φ_cont (hb : Cut g l b) : Continuous (rule g l b).Φ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact Real.continuous_exp.continuousAt.comp (intervalIntegral.integral_hasDerivAt_right (hb.cont.intervalIntegrable 0 x)
    hb.cont.stronglyMeasurable.stronglyMeasurableAtFilter hb.cont.continuousAt).continuousAt.neg

theorem Cut.mass (hb : Cut g l b) (hg : g ∈ Ioo (0:ℝ) 1) (hz : z ∈ Icc 0 l) :
    (∫ x in (0:ℝ)..θ g z, (rule g l b).Φ x) = g*(1-exp (-z)) := by
  rw [substitute hg hz.1 hb.Φ_cont]
  calc
    _ = ∫ x in (0:ℝ)..z, g*exp (-x) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hz.1]
      intro x hx
      simp only [hb.Φθ hg (show x ∈ Icc 0 l from ⟨hx.1,hx.2.trans hz.2⟩), kφ hg hx.1]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg,
        integral_exp, neg_zero, exp_zero]

end Sharp.IID.Common
