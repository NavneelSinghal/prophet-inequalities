module

public import ProphetSecretary.Proofs.FO.SmoothingOrder
import Mathlib.Tactic.Linarith

/-! The two continuity bounds of free-order.tex lines 669–679.
It suffices to control the error in the expectation of max(x,b) uniformly
in b. The errors add for both the online optimum and the prophet. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal

namespace Sharp.FO.Finish
variable {n : ℕ} {X Y : Family n}

open IID.Finite

def continuation (X : Family n) (σ : Order n) (k : ℕ) : ℝ :=
  if h : k < n then step (X (σ ⟨k,h⟩)) (continuation X σ (k+1)) else 0
termination_by n-k

@[simp] theorem continuation_end (X : Family n) (σ : Order n) : continuation X σ n = 0 := by
  rw [continuation, dite_eq_right (lt_irrefl _)]

theorem continuation_step (X : Family n) (σ : Order n) (i : Fin n) :
    continuation X σ i.val = step (X (σ i)) (continuation X σ (i.val+1)) := by
  rw [continuation, dite_eq_left i.isLt]

theorem freeOrder_eq (h : ∀ i, Offer (X i)) :
    freeOrder X = ⨆ σ, continuation X σ 0 := by
  exact congrArg iSup (funext fun σ => fixed_eq h σ _ (continuation_end X σ)
    (continuation_step X σ))

theorem step_lipschitz {μ : Law} (h : Offer μ) (b c : ℝ) :
    |step μ b - step μ c| ≤ |b-c| := by
  have := h.1
  have he (s t : ℝ) : step μ s - step μ t ≤ |s-t| := by
    have hi := step_integrable h t
    have hm : (∫ x, max x s ∂μ) ≤ ∫ x, max x t + |s-t| ∂μ := by
      apply integral_mono (step_integrable h _) (hi.add (integrable_const _))
      intro x
      exact max_le (le_add_of_le_of_nonneg (le_max_left ..) (abs_nonneg _))
        (by simp only [Pi.add_apply]; linarith [le_max_right x t, le_abs_self (s-t)])
    rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at hm
    exact sub_le_iff_le_add'.mpr hm
  exact abs_sub_le_iff.mpr ⟨he b c,(he c b).trans_eq (abs_sub_comm ..)⟩

theorem continuation_close (_hX : ∀ i, Offer (X i)) (hY : ∀ i, Offer (Y i))
    {e : Fin n → ℝ} (he : ∀ i b, |step (X i) b - step (Y i) b| ≤ e i) (σ : Order n) :
    |continuation X σ 0 - continuation Y σ 0| ≤ ∑ i, e i := by
  let d := fun k => |continuation X σ k - continuation Y σ k|
  have h (i : Fin n) : d i.val - d (i.val+1) ≤ e (σ i) := by
    unfold d
    rw [continuation_step X σ i, continuation_step Y σ i,sub_le_iff_le_add]
    refine le_trans (abs_sub_le _ (step (Y (σ i)) (continuation X σ (i.val+1))) _) ?_
    exact add_le_add (he _ _) (step_lipschitz (hY _) _ _)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Equiv.sum_comp, Fin.sum_univ_eq_sum_range (fun i => d i - d (i+1)), Finset.sum_range_sub'] at ht
  simpa [d] using ht

theorem freeOrder_close (hX : ∀ i, Offer (X i)) (hY : ∀ i, Offer (Y i))
    {e : Fin n → ℝ} (he : ∀ i b, |step (X i) b - step (Y i) b| ≤ e i) :
    freeOrder X ≤ freeOrder Y + ∑ i, e i := by
  rw [freeOrder_eq hX, freeOrder_eq hY]
  apply ciSup_le
  intro σ
  have hu := le_ciSup (finite_range (fun τ => continuation Y τ 0)).bddAbove σ
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (continuation_close hX hY he σ))).trans
    (add_le_add_left hu _)

def benchmark (X : Family n) (b : ℝ) := ∫ x, top b x ∂Measure.pi X

theorem benchmark_joint {X : Family (n+1)} (h : ∀ i, Offer (X i)) (b : ℝ) :
    Integrable (fun z : ℝ × (Fin n → ℝ) => max z.1 (top b z.2))
      ((X 0).prod (Measure.pi fun j => X j.succ)) := by
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (h i).1
  exact ((h 0).2.2.comp_fst _).sup
    ((top_integrable (X := fun j : Fin n => X j.succ) (fun j => h j.succ) b).comp_snd _)

theorem benchmark_close (hX : ∀ i, Offer (X i)) (hY : ∀ i, Offer (Y i))
    {e : Fin n → ℝ} (he : ∀ i b, |step (X i) b - step (Y i) b| ≤ e i) (b : ℝ) :
    benchmark X b ≤ benchmark Y b + ∑ i, e i := by
  induction n generalizing b with
  | zero =>
    have : ∀ i, IsProbabilityMeasure (X i) := fun i => (hX i).1
    have : ∀ i, IsProbabilityMeasure (Y i) := fun i => (hY i).1
    simp [benchmark,top_zero]
  | succ n ih =>
    have : ∀ i, IsProbabilityMeasure (X i) := fun i => (hX i).1
    have : ∀ i, IsProbabilityMeasure (Y i) := fun i => (hY i).1
    let A := fun i : Fin n => X i.succ
    let B := fun i : Fin n => Y i.succ
    let d := ∑ i : Fin n, e i.succ
    let f := fun z : ℝ × (Fin n → ℝ) => max z.1 (top b z.2)
    have hB := top_integrable (X := B) (fun i => hY i.succ) b
    have hi : Integrable f ((X 0).prod (Measure.pi B)) :=
      ((hX 0).2.2.comp_fst _).sup (hB.comp_snd _)
    have hj : Integrable f ((Y 0).prod (Measure.pi B)) := benchmark_joint hY b
    have hi' : Integrable (fun x => benchmark B (max x b)) (X 0) := by
      simpa only [benchmark, f, top_max] using hi.integral_prod_left
    have hj' : Integrable (fun x => benchmark A (max x b)) (X 0) := by
      simpa only [benchmark,A,top_max] using (benchmark_joint hX b).integral_prod_left
    have hstep : (∫ x, benchmark B (max x b) ∂X 0) ≤ benchmark Y b + e 0 := by
      have hx : (∫ x, benchmark B (max x b) ∂X 0) = ∫ z, f z ∂(X 0).prod (Measure.pi B) := by
        rw [integral_prod _ hi]; simp only [benchmark,f,top_max]
      have hy : benchmark Y b = ∫ z, f z ∂(Y 0).prod (Measure.pi B) := by
        rw [benchmark,top_integral hY,integral_prod _ hj]; simp only [f,B,top_max]
      rw [hx,hy,integral_prod_symm _ hi,integral_prod_symm _ hj]
      have ht := integral_mono hi.integral_prod_right (hj.integral_prod_right.add
        (integrable_const (e 0))) (fun x =>
          sub_le_iff_le_add'.mp ((le_abs_self _).trans (he 0 (top b x))))
      simpa only [Pi.add_apply, integral_add hj.integral_prod_right (integrable_const (e 0)),
        integral_const,probReal_univ,one_smul] using ht
    rw [Fin.sum_univ_succ,← add_assoc]
    have hm : (∫ x, benchmark A (max x b) ∂X 0) ≤ ∫ x, benchmark B (max x b) + d ∂X 0 :=
      integral_mono hj' (hi'.add (integrable_const _)) fun x =>
        ih (X := A) (Y := B) (fun j => hX j.succ) (fun j => hY j.succ)
          (e := fun j => e j.succ) (fun j => he j.succ) _
    rw [integral_add hi' (integrable_const _), integral_const, probReal_univ, one_smul] at hm
    rw [benchmark,top_integral hX]
    exact hm.trans (add_le_add_left hstep _)

end Sharp.FO.Finish
