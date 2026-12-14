module

public import ProphetSecretary.Proofs.Windows.StripCertificate
public import ProphetSecretary.Proofs.Windows.StripNodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Construction of the actual test from ordinates. Using the exact cutoff
and the exact lower threshold is safe since rounding either one down can
only enlarge the set of labels to be considered by the recurrence. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip
open StripChord WeightsMesh StripDP

structure Input where
  d : Tables
  starIndex : ℕ
  weight : ℕ → ℤ
  ratio : ℕ → ℤ
  omega : ℕ → ℤ
  charge : ℕ → ℤ

def scaled (w : ℕ → ℤ) (i : ℕ) : ℝ := (w i:ℝ)/S

namespace Input
variable (p : Input) (r : Row)

def weights : Weights :=
  ⟨interp 4000 (scaled p.d.L),interp 4000 (scaled p.d.U),
    WeightsMesh.step 4000 (scaled p.weight),WeightsMesh.step 4000 (scaled p.ratio),interp 22 (scaled p.charge),
    WeightsMesh.step 4000 (scaled p.omega)⟩

def test : Test :=
  ⟨p.weights,reward r.base,coeff r.bonus,val r.lo,val r.hi,p.starIndex/4000,4000,1000,
    fun i => h (i/4000),coeff r.bonus * val r.lo,fun _ _ => 0,fun _ _ => 0⟩

theorem size : 0 < (p.test r).m := by change 0 < 4000; decide

theorem shape : Shape (p.test r) (scaled p.weight) (scaled p.ratio) (scaled p.omega) := by
  have hm := p.size r
  have hc : 0 < (chargeGrid (p.test r)).m := by change 0 < 22; decide
  exact ⟨interp_affine hm _,interp_affine hm _,interp_affine hc _,
    step_constant hm (scaled p.weight),step_constant hm (scaled p.ratio),step_constant hm (scaled p.omega),
    ⟨step_last hm (scaled p.weight),step_last hm (scaled p.ratio),step_last hm (scaled p.omega)⟩,
    step_meas 4000 (scaled p.weight),step_meas 4000 (scaled p.ratio),step_meas 4000 (scaled p.omega)⟩

theorem left (i : ℕ) : (p.test r).p.L ((p.test r).t i) = scaled p.d.L i :=
  interp_node (p.size r) (scaled p.d.L) i

theorem right (i : ℕ) : (p.test r).p.U ((p.test r).t i) = scaled p.d.U i :=
  interp_node (p.size r) (scaled p.d.U) i

theorem ell (j : ℕ) : (p.test r).p.ℓ ((chargeGrid (p.test r)).t j) = scaled p.charge j :=
  interp_node (show 0 < (chargeGrid (p.test r)).m by change 0 < 22; decide)
    (scaled p.charge) j

theorem grid : p.d.OnGrid (Kernel.tables (p.test r)) :=
  ⟨rfl,(p.shape r).L,(p.shape r).U,fun i _ => p.left r i,fun i _ => p.right r i⟩

def rangeOK := decide (p.starIndex ≤ 4000 ∧ p.starIndex * 250000 ≤ r.lo ∧
  r.lo ≤ r.hi ∧ r.hi ≤ 1000000000)

theorem parameters (hr : p.rangeOK r = true)
    (hn : ∀ i ≤ 4000, gInt r.base ≤ p.d.L i ∧ p.d.L i ≤ p.d.U i) :
    Parameters (p.test r) r := by
  simp only [rangeOK,decide_eq_true_eq] at hr
  obtain ⟨hm,hs,hl,hh⟩ := hr
  have h0 : 0 ≤ val r.lo := by unfold val; positivity
  have h1 : val r.lo ≤ val r.hi :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by norm_num)
  have h2 : val r.hi ≤ 1 := by
    have hh' : (r.hi:ℝ) ≤ 1000000000 := by exact_mod_cast hh
    unfold val
    linarith
  have h3 : (p.starIndex:ℝ)/4000 ≤ val r.lo := by
    have hs' : (p.starIndex:ℝ) * 250000 ≤ r.lo := by exact_mod_cast hs
    unfold val
    linarith
  have hc : 0 ≤ coeff r.bonus := by unfold coeff; split <;> norm_num
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨by change 0 ≤ (p.starIndex:ℝ)/4000; positivity,h3⟩,
    ⟨h0,h1⟩,h2,⟨p.starIndex,hm,?_⟩,⟨mul_nonneg hc h0,le_rfl⟩,?_,?_⟩
  · norm_num [test,Test.t]
  · intro i hi
    rw [p.left,p.right]
    change reward r.base ≤ _ ∧ _
    rw [reward_eq]
    have hs : (0:ℝ) ≤ S := by norm_num [S]
    exact ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr (hn i hi).1) hs,
      div_le_div_of_nonneg_right (Int.cast_le.mpr (hn i hi).2) hs⟩
  · intro i _
    have ht : 0 ≤ (p.test r).t i := by unfold Test.t; positivity
    have he : (p.test r).hlow i = h ((p.test r).t i) := by norm_num [test,Test.t]
    rw [he]
    exact ⟨le_max_of_le_left (mul_nonneg (by norm_num) ht),le_rfl⟩

end Input
end Sharp.Windows.Strip
