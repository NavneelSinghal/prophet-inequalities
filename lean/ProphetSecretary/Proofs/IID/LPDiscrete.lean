module

public import ProphetSecretary.Proofs.IID.LP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! iid/finite-horizons.tex, “Rational linear programs and algebraicity”.
Finite-support parameters and compactness in the enlarged optimization problem. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}

/-- Locations, probabilities, constant and mean excess. -/
abbrev Params (ι : Type) := (ι → ℝ) × (ι → ℝ) × ℝ × ℝ

namespace Discrete
variable {ι : Type} [Fintype ι] {q : Params ι}

def law (q : Params ι) : Law :=
  ∑ i, ENNReal.ofReal (q.2.1 i) • Measure.dirac (q.1 i)

def next (q : Params ι) (z : ℝ) : ℝ :=
  q.2.2.2 + ∑ i, q.2.1 i * max (q.1 i) z

def v (q : Params ι) : ℕ → ℝ
  | 0 => 0
  | j+1 => next q (v q j)

def u (q : Params ι) : ℕ → ℝ
  | 0 => q.2.2.1
  | j+1 => (((j:ℝ)+1) * next q (u q j) + max q.2.2.1 (v q (j+1))) / ((j:ℝ)+2)

def prophet (q : Params ι) : ℕ → ℝ → ℝ
  | 0, b => b
  | j+1, b => ∑ i, q.2.1 i * prophet q j (max (q.1 i) b)

def objective (n : ℕ) (q : Params ι) := n*q.2.2.2 + prophet q n q.2.2.1

def feasible (n : ℕ) (q : Params ι) : Prop :=
  q.1 ∈ Icc 0 1 ∧ q.2.1 ∈ Icc 0 1 ∧ q.2.2.1 ∈ Icc 0 1 ∧ q.2.2.2 ∈ Icc 0 1 ∧
  ∑ i, q.2.1 i = 1 ∧ u q n ≤ 1

theorem offer (h : feasible n q) : Offer (law q) := by
  obtain ⟨hy,hw,_,_,hs,_⟩ := h
  refine ⟨⟨?_⟩, ?_, integrable_finsetSum_measure.mpr (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)⟩
  · simp only [law, sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw.1 i), hs, ENNReal.ofReal_one]
  · rw [ae_iff]
    simp [law, show ∀ i, 0 ≤ q.1 i from hy.1]

theorem integral_formula (h : feasible n q) (f : ℝ → ℝ) :
    (∫ x, f x ∂law q) = ∑ i, q.2.1 i * f (q.1 i) := by
  unfold law
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h.2.1.1 i), smul_eq_mul]

theorem prophet_eq (h : feasible n q) (j : ℕ) (b : ℝ) :
    P (law q) b j = prophet q j b := by
  induction j generalizing b with
  | zero => exact P_zero b (offer h)
  | succ j ih =>
    rw [P_succ _ _ (offer h), integral_formula h, prophet]
    simp_rw [ih]

theorem objective_upper (h : feasible n q) : objective n q ≤ (cn n)⁻¹ := by
  have hd := h.2.2.1
  have hu := h.2.2.2.2.2
  rw [← one_div, le_div_iff₀ (cn_pos _), mul_comm, objective, ← prophet_eq h]
  refine capped_bound (v:=v q) (u:=u q) (offer h) hd ?_ h.2.2.2.1.1 rfl rfl hu ?_
  · rw [ae_iff]
    simp [law, show ∀ i, q.1 i ≤ 1 from h.1.2]
  · intro j _
    rw [u, v, mul_div_cancel₀ _ (by positivity)]
    simp only [step, integral_formula h, next, le_refl, and_self]

theorem next_mono (hw : 0 ≤ q.2.1) : Monotone (next q) := by
  intro x y h
  exact add_le_add_right (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (max_le_max le_rfl h) (hw i))) _

theorem recursion_le {p : LP K} (hp : p.feasible n) (hw : 0 ≤ q.2.1) (hd : q.2.2.1 = p.d)
    (h : ∀ j < n, next q (p.V j) ≤ p.update (p.V j) ∧ next q (p.U j) ≤ p.update (p.U j)) :
    u q n ≤ 1 := by
  obtain ⟨_,_,_,_,_,hv,hu,hun,hrec⟩ := hp
  suffices ∀ j ≤ n, v q j ≤ p.V j ∧ u q j ≤ p.U j from (this n le_rfl).2.trans hun
  intro j hj
  induction j with
  | zero => simp [v,u,hv,hu,hd]
  | succ j ih =>
    obtain ⟨hv',hu'⟩ := ih (by omega)
    have hv'' : v q (j+1) ≤ p.V (j+1) :=
      ((next_mono hw hv').trans (h j hj).1).trans (hrec j hj).1
    refine ⟨hv'', ?_⟩
    rw [u, hd, div_le_iff₀ (by positivity), mul_comm (p.U _)]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
      ((next_mono hw hu').trans (h j hj).2) (by positivity))
      (max_le_max le_rfl hv'')) (hrec j hj).2

theorem continuous_v (j : ℕ) : Continuous (fun q : Params ι => v q j) := by
  induction j with
  | zero => simp only [v]; fun_prop
  | succ j ih => simp only [v, next]; fun_prop

theorem continuous_u (j : ℕ) : Continuous (fun q : Params ι => u q j) := by
  induction j with
  | zero => simp only [u]; fun_prop
  | succ j ih =>
    have hv := continuous_v (ι:=ι) (j+1)
    simp only [u, next]
    fun_prop

theorem continuous_prophet (j : ℕ) {b : Params ι → ℝ} (hb : Continuous b) :
    Continuous (fun q : Params ι => prophet q j (b q)) := by
  induction j generalizing b with
  | zero => exact hb
  | succ j ih =>
    simp only [prophet]
    apply continuous_finsetSum
    intro i _
    exact Continuous.mul (by fun_prop) (ih (b:=fun q => max (q.1 i) (b q)) (by fun_prop))

theorem continuous_objective (n : ℕ) : Continuous (objective (ι:=ι) n) :=
  Continuous.add (by fun_prop) (continuous_prophet n (b:=fun q => q.2.2.1) (by fun_prop))

theorem compact (ι : Type) [Fintype ι] (n : ℕ) :
    IsCompact {q : Params ι | feasible n q} := by
  let S : Set (Params ι) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have hS : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hT : IsClosed {q : Params ι | ∑ i, q.2.1 i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hU : IsClosed {q : Params ι | u q n ≤ 1} := isClosed_le (continuous_u _) continuous_const
  convert hS.inter_right (hT.inter hU) using 1
  ext q
  simp only [feasible, mem_ofPred_eq, S, mem_inter_iff, mem_prod, and_assoc]

end Discrete

end Sharp.IID.Finite
