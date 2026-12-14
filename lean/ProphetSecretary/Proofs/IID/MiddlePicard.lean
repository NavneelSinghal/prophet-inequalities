module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! Picard enclosures on a time step with rectangular state space.
Clip the input of the field to the box, solve on a ball for the entire step,
and use the mean value theorem on each coordinate to remove the clipping. -/

@[expose] public section
noncomputable section
open Real Set
open scoped NNReal
namespace Sharp.IID.Middle

variable {n : ℕ} {a b : ℝ} {y lo hi L U : Fin n → ℝ}
  {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}

private def clip (lo hi x : Fin n → ℝ) (i : Fin n) :=
  max (lo i) (min (hi i) (x i))

private theorem clip_lip (lo hi : Fin n → ℝ) : LipschitzWith 1 (clip lo hi) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (dist_pi_le_iff (mul_nonneg (by simp) dist_nonneg)).mpr fun i => ?_
  have h : LipschitzWith 1 (fun z : Fin n → ℝ => clip lo hi z i) :=
    ((LipschitzWith.const (lo i)).max ((LipschitzWith.const (hi i)).min
      (LipschitzWith.eval (α := fun _ : Fin n => ℝ) i))).weaken (by simp)
  exact h.dist_le_mul x y

/-- Componentwise derivative bounds yield a rectangular enclosure for the
entire step. The endpoint tests suffice even when the bounds change sign
from one coordinate to another. -/
theorem step_box {x d : ℝ → Fin n → ℝ}
    (hy : y ∈ Icc lo hi) (hx : x a = y)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt x (d t) (Icc a b) t)
    (hf : ∀ t ∈ Icc a b, d t ∈ Icc L U)
    (hlo : lo ≤ y + (b-a) • L) (hhi : y + (b-a) • U ≤ hi)
    {t : ℝ} (ht : t ∈ Icc a b) : x t ∈ Icc lo hi := by
  rcases ht.1.eq_or_lt with he|ha
  · rw [← he,hx]
    exact hy
  have hh (i : Fin n) : lo i ≤ x t i ∧ x t i ≤ hi i := by
    have hc : ContinuousOn (fun s => x s i) (Icc a t) := by
      intro s hs
      exact ((hasDerivWithinAt_pi.mp (hd s ⟨hs.1,hs.2.trans ht.2⟩) i).continuousWithinAt).mono
        (Icc_subset_Icc_right ht.2)
    have hder (s) (hs : s ∈ Ioo a t) : HasDerivAt (fun z => x z i) (d s i) s := by
      have hm : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      exact (hasDerivWithinAt_pi.mp (hd s (Ioo_subset_Icc_self hm)) i).hasDerivAt
        (Icc_mem_nhds hm.1 hm.2)
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ ha hc hder
    have hds := hf s ⟨hs.1.le,hs.2.le.trans ht.2⟩
    rw [hx,eq_div_iff (sub_pos.mpr ha).ne'] at he
    have hl := mul_le_mul_of_nonneg_right (hds.1 i) (sub_nonneg.mpr ha.le)
    have hu := mul_le_mul_of_nonneg_right (hds.2 i) (sub_nonneg.mpr ha.le)
    constructor
    · rcases le_total 0 (L i) with h|h
      · linarith only [hy.1 i, he, hl, mul_nonneg h (sub_nonneg.mpr ha.le)]
      · have hb : lo i ≤ y i + (b-a)*L i := hlo i
        linarith only [hb, he, hl, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h]
    · rcases le_total (U i) 0 with h|h
      · linarith only [hy.2 i, he, hu, mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ha.le)]
      · have hb : y i + (b-a)*U i ≤ hi i := hhi i
        linarith only [hb, he, hu, mul_nonneg (sub_nonneg.mpr ht.2) h]
  exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩

/-- Existence and enclosure on a full time step using only regularity of
the vector field on the proposed box. No smallness condition on K is needed. -/
theorem picard (hab : a ≤ b) (hy : y ∈ Icc lo hi)
    (hc : ∀ x ∈ Icc lo hi, ContinuousOn (fun t => f t x) (Icc a b))
    (hl : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) (Icc lo hi))
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ Icc lo hi, f t x ∈ Icc L U)
    (hlo : lo ≤ y + (b-a) • L) (hhi : y + (b-a) • U ≤ hi) :
    ∃ x : ℝ → Fin n → ℝ, x a = y ∧ ∀ t ∈ Icc a b,
      x t ∈ Icc lo hi ∧ HasDerivWithinAt x (f t (x t)) (Icc a b) t := by
  let F := fun t => f t ∘ clip lo hi
  have hm (x : Fin n → ℝ) : clip lo hi x ∈ Icc lo hi :=
    ⟨fun _ => le_max_left _ _,fun i =>
      max_le ((hy.1 i).trans (hy.2 i)) (min_le_left _ _)⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := L) (b := U)).exists_bound_of_continuousOn
    continuousOn_id
  let M : ℝ≥0 := ⟨|B|, abs_nonneg B⟩
  let R : ℝ≥0 := ⟨M*(b-a), mul_nonneg M.2 (sub_nonneg.mpr hab)⟩
  have H : IsPicardLindelof F (⟨a,left_mem_Icc.mpr hab⟩ : Icc a b) y R 0 M K := by
    constructor
    · intro t ht
      simpa only [mul_one] using (hl t ht).comp (clip_lip lo hi).lipschitzOnWith
        (show MapsTo (clip lo hi) (Metric.closedBall y R) (Icc lo hi) from fun x _ => hm x)
    · exact fun x _ => hc _ (hm x)
    · exact fun t ht x _ => (hB _ (hd t ht _ (hm x))).trans (le_abs_self B)
    · simp [R,max_eq_left (sub_nonneg.mpr hab)]
      exact le_rfl
  obtain ⟨x,hx,hx'⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨x,hx,fun t ht => ?_⟩
  have hxt := step_box (d := fun s => F s (x s)) hy hx hx'
    (fun s hs => hd s hs _ (hm (x s))) hlo hhi ht
  have he : clip lo hi (x t) = x t := by
    funext i
    exact (congrArg (max (lo i)) (min_eq_right (hxt.2 i))).trans (max_eq_right (hxt.1 i))
  exact ⟨hxt,(hx' t ht).congr_deriv (congrArg (f t) he)⟩

end Sharp.IID.Middle
