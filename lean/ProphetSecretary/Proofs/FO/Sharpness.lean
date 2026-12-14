module

public import ProphetSecretary.Proofs.FO.SharpnessRecursion
public import ProphetSecretary.Proofs.FO.SmoothingOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Extreme
open Quad IID.Finite
variable {g u v : ℝ} {n : ℕ}

/-- In an IID family all fixed orders have the same continuation values. -/
theorem iid_freeOrder {μ : Law} (hμ : Offer μ) (n : ℕ) :
    freeOrder (fun _ : Fin n => μ) = V μ n := by
  let c := fun j => V μ (n-j)
  have he (σ : Order n) : (⨆ r, payoff (fun _ => μ) r σ) = V μ n := by
    refine Finish.fixed_eq (X:=fun _ => μ) (fun _ => hμ) σ c
      (by simp [c,V]) ?_
    intro i
    dsimp only [c]
    rw [show n-i.val = n-(i.val+1)+1 by omega, V]
    rfl
  simp [freeOrder,he]

theorem iid_infimum {μ : Law} (hn : 0 < n) (hμ : Offer μ) (hp : 0 < P μ 0 n) :
    iidConstant ≤ V μ n / P μ 0 n := by
  unfold iidConstant
  refine csInf_le ⟨0,?_⟩ ⟨n,(fun _ => μ),⟨hn,fun _ => hμ,hp⟩,fun _ _ => rfl,?_⟩
  · rintro _ ⟨k,X,⟨hk,hX,hP⟩,hi,rfl⟩
    let i : Fin k := ⟨0,hk⟩
    have he : X = fun _ => X i := funext fun j => hi j i
    have hv (j : ℕ) : 0 ≤ V (X i) j := by
      induction j with
      | zero => exact le_rfl
      | succ _ ih => exact step_nonneg _ ih
    apply div_nonneg _ hP.le
    rw [he,iid_freeOrder (hX i)]
    exact hv _
  · rw [iid_freeOrder hμ]
    rfl

/-- free-order.tex:1762–1878. The bounded component is the transform
B(U^n), and the independent large prize is chosen as H(n) = n + b + 1. -/
theorem iid_upper (hg : g ∈ Ioo (0:ℝ) 1) (hJ : J g = 1) : iidConstant ≤ g := by
  have hp := prophet_limit hg
  have hv := continuation_limit hg hJ
  have hb := B_pos hg
  have hg' := hg.1
  have hp' : 0 < B g 1 / g := div_pos hb hg'
  have hl := hv.div hp hp'.ne'
  rw [show B g 1 / (B g 1 / g) = g by field_simp] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0, hp.eventually (lt_mem_nhds hp')] with n hn h
  exact iid_infimum hn (example_offer hg hn) h

theorem iid_le_root (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (hJ : J root = 1) : iidConstant ≤ root :=
  iid_upper ⟨by linarith [hg.1],by linarith [hg.2]⟩ hJ

end Sharp.FO.Extreme
