module

public import ProphetSecretary.Proofs.Windows.StripRow
public import ProphetSecretary.Proofs.Windows.StripBaseBudget
import Mathlib.Tactic.Ring

/-! The prefix quadrature in terms of prefix sums of integer ordinates. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip
open StripChord WeightsMesh StripDP GridCost

def pairSum (w : ℕ → ℤ) := subtotal (fun k => w k + w (k+1))

theorem pairSum_succ (w : ℕ → ℤ) (i : ℕ) :
    pairSum w (i+1) = pairSum w i + (w i + w (i+1)) := rfl

namespace Input
variable (p : Input) (r : Row) {i j : ℕ}

theorem H_node (hj : j ≤ 4000) :
    (p.full r).p.H ((p.full r).t j) = (subtotal p.weight j : ℝ)/(4000*S) := by
  have he := Chi.moments_A (H:=(p.test r).p.H) (p.size r) (p.shape r).weight (Nat.zero_le j) hj
  change (p.test r).p.H ((p.test r).t j) = _
  rw [Weights.H]
  simp only [Chi.moments,node_zero,Nat.Ico_zero_eq_range] at he
  rw [he,subtotal_eq,show (p.test r).m = 4000 from rfl]
  unfold scaled
  rw [← Finset.sum_div]
  push_cast
  ring

private theorem zeta_nodes {f : Fn} (w : ℕ → ℤ) (b : ℝ)
    (hf : Affine (p.test r) f) (hn : ∀ i, f ((p.test r).t i) = scaled w i)
    (hij : i ≤ j) (hj : j ≤ 4000) :
    ζ f b ((p.test r).t j) ((p.test r).t i) =
      1 - b * (((pairSum w j - pairSum w i : ℤ) : ℝ)/(8000*S)) := by
  rw [ζ_eq (p.size r) hf b hij hj,show (p.test r).m = 4000 from rfl]
  simp only [hn,scaled,pairSum,subtotal_eq,← Finset.sum_Ico_eq_sub _ hij]
  push_cast
  congr 2
  rw [Finset.sum_div,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem zeta_L (b : ℝ) (hij : i ≤ j) (hj : j ≤ 4000) :
    ζ (p.full r).p.L b ((p.full r).t j) ((p.full r).t i) =
      1 - b * (((pairSum p.d.L j - pairSum p.d.L i : ℤ) : ℝ)/(8000*S)) :=
  p.zeta_nodes r p.d.L b (p.shape r).L (p.left r) hij hj

theorem zeta_U (b : ℝ) (hij : i ≤ j) (hj : j ≤ 4000) :
    ζ (p.full r).p.U b ((p.full r).t j) ((p.full r).t i) =
      1 - b * (((pairSum p.d.U j - pairSum p.d.U i : ℤ) : ℝ)/(8000*S)) :=
  p.zeta_nodes r p.d.U b (p.shape r).U (p.right r) hij hj

theorem H_mid (hi : i < 4000) :
    (p.full r).p.H (Prefix.mid (p.full r) i) =
      ((2*subtotal p.weight i + p.weight i : ℤ) : ℝ)/(8000*S) := by
  have h := (p.shape r).mesh (p.size r)
  have hm : Kernel.Mesh (p.full r) := ⟨h.L,h.H⟩
  rw [Prefix.mid_H hm hi,p.H_node r hi.le,p.H_node r hi,subtotal]
  push_cast
  ring

theorem zeta_mid (ha : (p.full r).valid) (hij : i < j) (hj : j ≤ 4000) :
    ζ (p.full r).p.L 1 ((p.full r).t j) (Prefix.mid (p.full r) i) =
      1 - ((4*(pairSum p.d.L j - pairSum p.d.L i) - 3*p.d.L i - p.d.L (i+1) : ℤ) : ℝ)/
        (32000*S) := by
  have h := (p.shape r).mesh (p.size r)
  have hm : Kernel.Mesh (p.full r) := ⟨h.L,h.H⟩
  have hn (k : ℕ) : (p.full r).p.L ((p.full r).t k) = scaled p.d.L k := p.left r k
  rw [Prefix.mid_zeta ha hm hj hij,p.zeta_L r 1 hij.le hj,p.zeta_L r 1 hij hj,
    hn,hn,show (p.full r).m = 4000 from rfl,pairSum_succ]
  unfold scaled
  push_cast
  ring

end Input
end Sharp.Windows.Strip
