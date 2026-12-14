module

public import ProphetSecretary.Proofs.IID.MiddleAugmentData
public import ProphetSecretary.Proofs.IID.MiddleRegular
public import ProphetSecretary.Proofs.IID.MiddleVariation
public import ProphetSecretary.Proofs.IID.MiddleFieldsData
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The trailing block of the augmented field evaluates the state derivative
on the trailing vector. Transfer its parameter derivative across a step. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace Sharp.IID.Middle.Expr
variable {n : ℕ} {F : Fin n → Expr n} {t : ℝ} {x : Fin n → ℝ} {z : Fin (n+n) → ℝ}

theorem eval_diff {e : Expr n} (hr : regular t (primal z) e)
    {s : ℝ} {u : ℝ → Fin n → ℝ} (hu : HasDerivAt u (tangent z) s)
    (he : u s = primal z) :
    HasDerivAt (fun r => eval t (u r) e) (eval t z e.diff) s := by
  induction e with
  | num c =>
    simp only [eval,diff,show Q.val 0 = 0 by simp [Q.val]]
    exact hasDerivAt_const _ _
  | time =>
    simp only [eval,diff,show Q.val 0 = 0 by simp [Q.val]]
    exact hasDerivAt_const _ _
  | state i => exact hasDerivAt_pi.mp hu i
  | add a b ia ib => exact (ia hr.1).fun_add (ib hr.2)
  | neg a ia => exact (ia hr).neg
  | mul a b ia ib =>
    refine ((ia hr.1).fun_mul (ib hr.2)).congr_deriv ?_
    simp only [diff,eval,eval_embed,he]
  | div a b ia ib =>
    rw [regular] at hr
    have hn : eval t (u s) b ≠ 0 := he.symm ▸ hr.2.2.ne'
    refine ((ia hr.1).fun_div (ib hr.2.1) hn).congr_deriv ?_
    simp only [diff,eval,eval_embed,← he]
    field_simp
    ring
  | ex a ia =>
    refine (ia hr).exp.congr_deriv ?_
    simp only [diff,eval,eval_embed,he]

private def field (F : Fin n → Expr n) (p : ℝ × (Fin n → ℝ)) :=
  fun i => eval p.1 p.2 (F i)

private def A (F : Fin n → Expr n) (t : ℝ) (x : Fin n → ℝ) :=
  (fderiv ℝ (field F) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))

private theorem smooth (hr : ∀ i, regular t x (F i)) :
    ContDiffAt ℝ ∞ (field F) (t,x) :=
  contDiffAt_pi.mpr fun i => smooth_at (hr i)

private theorem partial_derivative (hr : ∀ i, regular t x (F i)) :
    HasFDerivAt (fun y i => eval t y (F i)) (A F t x) x :=
  ((smooth hr).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)

private theorem apply_A (hr : ∀ i, regular t (primal z) (F i)) :
    A F t (primal z) (tangent z) = fun i => eval t z (F i).diff := by
  let u := fun s : ℝ => primal z + s • tangent z
  have he : u 0 = primal z := by simp [u]
  have hu : HasDerivAt u (tangent z) 0 := by
    simpa [u] using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent z)).const_add (primal z))
  have hd : HasFDerivAt (fun y i => eval t y (F i)) (A F t (primal z)) (u 0) := by
    rw [he]; exact partial_derivative hr
  exact (hd.comp_hasDerivAt 0 hu).unique
    (hasDerivAt_pi.mpr fun i => eval_diff (hr i) hu he)

variable {a b l₀ : ℝ} {D : Set (Fin n → ℝ)} {y : ℝ → ℝ → Fin n → ℝ}
    {w : ℝ → Fin (n+n) → ℝ}

/-- If the leading coordinates agree with the reference trajectory, then
the trailing coordinates carry its parameter derivative from a to b. -/
theorem sensitivity (hab : a ≤ b) (hD : IsCompact D) (hconv : Convex ℝ D)
    (hr : ∀ t ∈ Icc a b, ∀ x ∈ D, ∀ i, regular t x (F i))
    (hy : ∀ᶠ l in 𝓝 l₀, ∀ t ∈ Icc a b, y l t ∈ D ∧
      HasDerivWithinAt (y l) (fun i => eval t (y l t) (F i)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w
      (fun i => eval t (w t) (augment F i)) (Icc a b) t)
    (hproj : ∀ t ∈ Icc a b, primal (w t) = y l₀ t)
    (ha : HasDerivAt (fun l => y l a) (tangent (w a)) l₀) :
    HasDerivAt (fun l => y l b) (tangent (w b)) l₀ := by
  refine variation (F := fun t x i => eval t x (F i)) (A := A F)
    (p := fun s => tangent (w s)) hab hD hconv
    (fun t ht x hx => partial_derivative (hr t ht x hx)) ?_ hy ?_ ha
  · rintro ⟨t,x⟩ h
    have hc := (smooth (hr t h.1 x h.2)).continuousAt_fderiv (by simp)
    exact (hc.clm_comp (continuousAt_const
      (y := ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)))).continuousWithinAt
  · intro t ht
    have hm : primal (w t) ∈ D := (hproj t ht).symm ▸ (hy.self_of_nhds t ht).1
    rw [← hproj t ht,apply_A (hr t ht _ hm)]
    refine hasDerivWithinAt_pi.mpr fun i => ?_
    simpa only [tangent,augment,Fin.append_right] using
      hasDerivWithinAt_pi.mp (hw t ht) (Fin.natAdd n i)

theorem project_solves (hw : Fields.Solves (augment F) w) :
    Fields.Solves F (fun s => primal (w s)) :=
  project hw

/-- An entire family of augmented solutions can use the regularity of its
own enclosure. The derivative conclusion concerns the first block of the
family, so this also applies to the second augmentation. -/
theorem sensitivity_augmented {S : Set (Fin (n+n) → ℝ)}
    {z : ℝ → ℝ → Fin (n+n) → ℝ}
    (hab : a ≤ b) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hr : ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ i, regular t x (augment F i))
    (hz : ∀ᶠ l in 𝓝 l₀, ∀ t ∈ Icc a b, z l t ∈ S ∧
      HasDerivWithinAt (z l) (fun i => eval t (z l t) (augment F i)) (Icc a b) t)
    (ha : HasDerivAt (fun l => primal (z l a)) (tangent (z l₀ a)) l₀) :
    HasDerivAt (fun l => primal (z l b)) (tangent (z l₀ b)) l₀ := by
  let P : (Fin (n+n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    ⟨⟨primal, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hc : Continuous P := continuous_pi fun i => continuous_apply (i.castAdd n)
  refine sensitivity (F := F) (y := fun l t => primal (z l t)) (w := z l₀)
    hab (hS.image hc) (hconv.linear_image P) ?_ ?_
    (fun t ht => (hz.self_of_nhds t ht).2) (fun _ _ => rfl) ha
  · rintro t ht _ ⟨x,hx,rfl⟩
    exact regular_augment.mp (hr t ht x hx)
  · filter_upwards [hz] with l hl t ht
    exact ⟨⟨z l t,(hl t ht).1,rfl⟩,project (fun s hs => (hl s hs).2) t ht⟩

end Sharp.IID.Middle.Expr
