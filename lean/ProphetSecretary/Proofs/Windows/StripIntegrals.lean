module

public import ProphetSecretary.Proofs.Windows.StripChiMoments

/-! Exact grid formulas for the denominator and the cumulative step weights. -/

@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.WeightsMesh
open StripDP.Chi

variable {a : Test} {i j : ℕ} {f : Fn} {w : ℕ → ℝ}

theorem ζ_eq (hm : 0 < a.m) (hf : Affine a f) (b : ℝ) (hij : i ≤ j) (hj : j ≤ a.m) :
    ζ f b (a.t j) (a.t i) = 1 - b *
      ((∑ k ∈ Finset.Ico i j, (f (a.t k) + f (a.t (k+1)))/2)/a.m) := by
  have hc : Constant a (fun _ => 1) (fun _ => 1) := fun _ _ _ _ => rfl
  unfold ζ
  exact congrArg (fun y : ℝ => 1 - b*y)
    (by simpa only [moments,one_mul] using moments_B hm hc hf hij hj)

theorem b_eq (hm : 0 < a.m) (hw : Constant a a.p.ω w) (hi : i < a.m) :
    a.b i = w i/a.m := by
  have hcell : Finset.Ico i i.succ = {i} := by
    ext k
    rw [Finset.mem_Ico, Finset.mem_singleton]
    omega
  simpa only [Test.b,moments,hcell,Finset.sum_singleton] using
    moments_A (H:=a.p.H) hm hw (Nat.le_succ i) hi

theorem earlier_eq (hm : 0 < a.m) (hw : Constant a a.p.ω w) (hi : i ≤ a.m) :
    a.earlier i = (∑ k ∈ Finset.range i, w k)/a.m := by
  rw [Test.earlier,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ hk => b_eq hm hw ((Finset.mem_range.mp hk).trans_le hi)

end Sharp.Windows.Strip.WeightsMesh
