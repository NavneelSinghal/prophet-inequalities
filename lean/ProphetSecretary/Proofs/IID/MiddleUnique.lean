module

public import ProphetSecretary.Proofs.IID.MiddlePath
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniqueness for the two early-time coordinates after changing time
to S(v). The integrating factor uses S itself, so no regularity of its
derivative at the splice point is needed. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle.Path

private def field (z : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ((1-z.1)*z.2.2*exp z.2.1/lower,-z.2.1*z.2.2)

private theorem component {a b d L : ℝ} (hd : |a| ≤ d) (hb : |b| ≤ L*d) :
    a*b ≤ L*d^2 := by
  calc a*b ≤ |a*b| := le_abs_self _
       _ ≤ d*(L*d) := by
         rw [abs_mul]
         exact mul_le_mul hd hb (abs_nonneg _) ((abs_nonneg _).trans hd)
       _ = _ := by ring

private theorem energy {a b x y L : ℝ} (hl : 0 ≤ L)
    (h : max |x| |y| ≤ L * max |a| |b|) :
    2*a*x + 2*b*y ≤ 4*L*(a^2+b^2) := by
  have ha := component (le_max_left |a| |b|) ((le_max_left _ _).trans h)
  have hb := component (le_max_right |a| |b|) ((le_max_right _ _).trans h)
  have hc : (max |a| |b|)^2 ≤ a^2+b^2 := by
    rcases le_total |a| |b| with h|h
    · rw [max_eq_right h,sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h,sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc hl]

variable {l c : ℝ} (p : Path l c)

theorem early_unique {b k : ℝ → ℝ} (hb : ContinuousOn b (Icc c l))
    (hk : ContinuousOn k (Icc c l)) (hb0 : b c = 0) (hk0 : k c = 1)
    (ho : ∀ v ∈ Ioo c l, HasDerivAt b (p.slope v*(1-p.S v)*k v*exp (b v)/lower) v ∧
      HasDerivAt k (-p.slope v*b v*k v) v) (v : ℝ) (hv : v ∈ Icc c l) :
    p.K v = k v := by
  let X := fun s => (p.S s, p.B s, p.K s)
  let Y := fun s => (p.S s, b s, k s)
  have hc := p.Sc.mono (Icc_subset_Icc_left (b := l) p.cp.le)
  have hX : ContinuousOn X (Icc c l) := hc.prodMk (p.Bc.prodMk p.Kc)
  have hY : ContinuousOn Y (Icc c l) := hc.prodMk (hb.prodMk hk)
  have hf : ContDiff ℝ 1 field := by unfold field; fun_prop
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hX).union (isCompact_Icc.image_of_continuousOn hY))
    hf.locallyLipschitz.locallyLipschitzOn
  let M := (L : ℝ)
  let E (s : ℝ) := ((p.B s-b s)^2+(p.K s-k s)^2)*exp (-(4*M)*p.S s)
  have hmon : AntitoneOn E (Icc c l) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c l) ?_ ?_ ?_
    · exact (((p.Bc.sub hb).pow 2).add ((p.Kc.sub hk).pow 2)).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hc))
    · rw [interior_Icc]
      intro t ht
      obtain ⟨db,dk,_⟩ := p.early t ht
      obtain ⟨db',dk'⟩ := ho t ht
      have ds := (p.ode t ⟨p.cp.trans ht.1,ht.2⟩ ht.1.ne').1
      exact ((((db.sub db').pow 2).add ((dk.sub dk').pow 2)).mul
        (ds.const_mul (-(4*M))).exp).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have hm := Ioo_subset_Icc_self ht
    have ds := (p.ode t ⟨p.cp.trans ht.1,ht.2⟩ ht.1.ne').1
    have hs : 0 ≤ p.slope t := by
      have h := p.Smono.monotoneOn.derivWithin_nonneg (x := t)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),ds.deriv] at h
      exact h
    have h₁ : X t ∈ (X '' Icc c l) ∪ (Y '' Icc c l) := Or.inl ⟨t,hm,rfl⟩
    have h₂ : Y t ∈ (X '' Icc c l) ∪ (Y '' Icc c l) := Or.inr ⟨t,hm,rfl⟩
    have hf' := hL.dist_le_mul _ h₁ _ h₂
    simp only [X,Y,field,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,
      max_eq_right ((abs_nonneg (p.B t-b t)).trans (le_max_left _ |p.K t-k t|))] at hf'
    have hbound := energy L.coe_nonneg hf'
    obtain ⟨db,dk,_⟩ := p.early t ht
    obtain ⟨db',dk'⟩ := ho t ht
    have hd := (((db.sub db').pow 2).add ((dk.sub dk').pow 2)).mul
      (ds.const_mul (-(4*M))).exp
    apply le_of_eq_of_le (show deriv E t = _ from hd.deriv) ?_
    have hdiff := sub_nonpos.mpr (mul_le_mul_of_nonneg_left hbound hs)
    have hneg := mul_nonpos_of_nonpos_of_nonneg hdiff (exp_pos (-(4*M)*p.S t)).le
    apply le_trans (le_of_eq _) hneg
    dsimp [M]
    ring
  have h0 : E c = 0 := by simp [E,hb0,hk0,p.B0,p.K0]
  have hle := (hmon (left_mem_Icc.mpr p.cl.le) hv hv.1).trans_eq h0
  have hsum := nonpos_of_mul_nonpos_left hle (exp_pos _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hsum) (sq_nonneg _)))

end Sharp.IID.Middle.Path
