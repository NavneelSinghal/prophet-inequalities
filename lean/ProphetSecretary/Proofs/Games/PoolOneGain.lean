module

public import ProphetSecretary.Proofs.Games.FlowEquation
public import ProphetSecretary.Proofs.Games.Pending
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convexity estimates for replacing a single label with a stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Pool
open Game Flow

def poolOne (G : Game) (i : ℕ) :=
  (G.without (i+1)).addStream ((G.law i).restrict (Ioi 0))

variable {G : Game} {i : ℕ} {B t u v w : ℝ} {μ : Law}

private theorem integrable_pos [IsFiniteMeasure μ] (hi : Integrable id μ) (x : ℝ) :
    Integrable (fun y => pos (y-x)) μ :=
  (hi.sub (integrable_const x)).sup (integrable_const (0:ℝ))

private theorem average_integral {f g : ℝ → ℝ} (t : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (1-t)*(∫ x, f x ∂μ) + t*(∫ x, g x ∂μ) =
      ∫ x, (1-t)*f x + t*g x ∂μ := by
  rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]

private theorem weighted_le {x y z a b : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ≤ (1-t)*y+t*z) (hy : y ≤ a) (hz : z ≤ b) :
    x ≤ (1-t)*a+t*b :=
  hx.trans (add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hz ht.1))

private theorem stream_convex [IsFiniteMeasure μ] (hi : Integrable id μ)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : (1-t)*v+t*w ≤ u) :
    gain μ u ≤ (1-t)*gain μ v + t*gain μ w := by
  have hp := integrable_pos hi
  rw [gain,gain,gain,average_integral t (hp v) (hp w)]
  refine integral_mono (hp u) (((hp v).const_mul _).add ((hp w).const_mul _)) ?_
  intro x
  change max (x-u) 0 ≤ (1-t) * max (x-v) 0 + t * max (x-w) 0
  exact max_le
    (weighted_le ht (by linarith only [hu] : x-u ≤ (1-t)*(x-v)+t*(x-w))
      (le_max_left _ _) (le_max_left _ _))
    (weighted_le ht (by ring_nf; exact le_rfl : (0:ℝ) ≤ (1-t)*0+t*0)
      (le_max_right _ _) (le_max_right _ _))

/-- The expected reward from receiving a label is increasing and convex
as a function of its rejection price. -/
theorem label_convex (ho : Offer μ) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ≤ (1-t)*v+t*w) :
    gain μ u + u ≤ (1-t)*(gain μ v+v) + t*(gain μ w+w) := by
  have := ho.1
  let f (z x : ℝ) := pos (x-z)+z
  have hi (z : ℝ) : Integrable (f z) μ :=
    (integrable_pos ho.2.2 z).add (integrable_const _)
  have he (z : ℝ) : gain μ z + z = ∫ x, f z x ∂μ := by
    unfold f
    rw [integral_add (integrable_pos ho.2.2 z) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    rfl
  have hmax (z x : ℝ) : f z x = max x z := by
    rw [show f z x = max (x-z) 0+z from rfl,← sub_self z,max_sub_sub_right,sub_add_cancel]
  rw [he,he,he,average_integral t (hi v) (hi w)]
  refine integral_mono (hi u) (((hi v).const_mul _).add ((hi w).const_mul _)) ?_
  intro x
  change f u x ≤ (1-t)*f v x + t*f w x
  rw [hmax,hmax,hmax]
  exact max_le (weighted_le ht (by exact le_of_eq (by ring) : x ≤ (1-t)*x+t*x)
    (le_max_left _ _) (le_max_left _ _))
    (weighted_le ht hu (le_max_right _ _) (le_max_right _ _))

/-- The original stream contributes a convex gain. For the added stream,
use that its price is at least the price with the label removed. -/
theorem stream_le (h : regular G B) (hi : i ∈ G.active)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : (1-t)*v+t*w ≤ u) (hv : v ≤ w) :
    gain (poolOne G i).ν u ≤
      (1-t)*gain G.ν v + t*gain G.ν w + gain (G.law i) v := by
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have ho := (h.1.2.2.1 i hi).1
  have := ho.1
  have hp := integrable_pos ho.2.2
  change gain (G.ν + (G.law i).restrict (Ioi 0)) u ≤ _
  rw [gain,integral_add_measure (integrable_pos (stream_integrable h) u)
    ((hp u).integrableOn)]
  refine add_le_add (stream_convex (stream_integrable h) ht hu) ?_
  have htu : v ≤ u := by linarith only [hu,mul_le_mul_of_nonneg_left hv ht.1]
  refine (setIntegral_le_integral (hp u) (.of_forall fun _ => le_max_right _ _)).trans ?_
  exact integral_mono (hp u) (hp v) (fun x => max_le_max (sub_le_sub_left htu x) le_rfl)

end Sharp.PS.Pool
