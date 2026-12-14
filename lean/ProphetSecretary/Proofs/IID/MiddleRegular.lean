module

public import ProphetSecretary.Proofs.IID.MiddleExpr
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Regularity of a middle-schedule vector field. At every point in the
enclosing box the denominator checks give smoothness in time and state
jointly. This supplies both the uniform Lipschitz bound for Picard's theorem
and all orders of differentiability used by the Taylor enclosure. -/

@[expose] public section
noncomputable section
open Real Set
open scoped NNReal ContDiff
namespace Sharp.IID.Middle.Expr

variable {n : ℕ}

theorem smooth_at {e : Expr n} {t : ℝ} {x : Fin n → ℝ} (he : regular t x e) :
    ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => eval z.1 z.2 e) (t,x) := by
  induction e with
  | num c => simp only [eval]; exact contDiffAt_const
  | time => simp only [eval]; exact contDiffAt_fst
  | state i => simp only [eval]; fun_prop
  | add a b ia ib =>
    rw [regular] at he
    simp only [eval]
    exact (ia he.1).add (ib he.2)
  | neg a ia =>
    simp only [eval]
    exact (ia he).neg
  | mul a b ia ib =>
    rw [regular] at he
    simp only [eval]
    exact (ia he.1).mul (ib he.2)
  | div a b ia ib =>
    rw [regular] at he
    simp only [eval]
    exact (ia he.1).div (ib he.2.1) he.2.2.ne'
  | ex a ia =>
    simp only [eval]
    exact (ia he).exp

variable {a b : ℝ} {lo hi : Fin n → ℝ} {F : Fin n → Expr n}
  (hr : ∀ t ∈ Icc a b, ∀ x ∈ Icc lo hi, ∀ i, regular t x (F i))
include hr

theorem smooth_box :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => fun i => eval z.1 z.2 (F i))
      (Icc a b ×ˢ Icc lo hi) := by
  rintro ⟨t,x⟩ h
  exact (contDiffAt_pi.mpr fun i => smooth_at (hr t h.1 x h.2 i)).contDiffWithinAt

theorem time_cont : ∀ x ∈ Icc lo hi,
    ContinuousOn (fun t i => eval t x (F i)) (Icc a b) := by
  intro x hx
  exact (smooth_box hr).continuousOn.comp
    (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,hx⟩)

theorem uniform_lip : ∃ K : ℝ≥0, ∀ t ∈ Icc a b,
    LipschitzOnWith K (fun x i => eval t x (F i)) (Icc lo hi) := by
  obtain ⟨K,hK⟩ := (smooth_box hr).exists_lipschitzOnWith (by simp)
    ((convex_Icc ..).prod (convex_Icc ..)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K, fun t ht x hx y hy => ?_⟩
  have h := hK (show (t,x) ∈ Icc a b ×ˢ Icc lo hi from ⟨ht,hx⟩)
    (show (t,y) ∈ Icc a b ×ˢ Icc lo hi from ⟨ht,hy⟩)
  simpa only [Prod.edist_eq, edist_self, zero_sup] using h

theorem solution_smooth (hab : a < b) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Icc a b, x t ∈ Icc lo hi ∧
      HasDerivWithinAt x (fun i => eval t (x t) (F i)) (Icc a b) t)
    (i : Fin n) : ContDiffOn ℝ ∞ (fun t => x t i) (Icc a b) := by
  have hs := uniqueDiffOn_Icc hab
  have hd : DifferentiableOn ℝ x (Icc a b) :=
    fun t ht => (hx t ht).2.differentiableWithinAt
  suffices hh : ContDiffOn ℝ ∞ x (Icc a b) from contDiffOn_pi.mp hh i
  apply contDiffOn_infty.mpr
  intro j
  induction j with
  | zero => simpa using hd.continuousOn
  | succ j ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs]
    refine ⟨hd, by simp, ?_⟩
    have hc : ContDiffOn ℝ j (fun t => (t,x t)) (Icc a b) := contDiffOn_id.prodMk ih
    have hm : MapsTo (fun t => (t,x t)) (Icc a b) (Icc a b ×ˢ Icc lo hi) :=
      fun t ht => ⟨ht,(hx t ht).1⟩
    exact (((smooth_box hr).of_le (by simp)).comp hc hm).congr
      (fun t ht => (hx t ht).2.derivWithin (hs t ht))

end Sharp.IID.Middle.Expr
