module

public import ProphetSecretary.Proofs.IID.Ranks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! iid/finite-horizons.tex, “Rational linear programs and algebraicity”.
The list law, including ties, and the explicit LP objective (equation lpobj). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}

/-- The tail function of the maximum of n draws and a constant d. -/
def prophetTail (μ : Law) (d : ℝ) (n : ℕ) (z : ℝ) :=
  if z < d then 1 else 1 - (1 - tprob μ z)^n

theorem prophetTail_spec (hμ : Offer μ) (hd : 0 ≤ d) (n : ℕ) :
    IntegrableOn (prophetTail μ d n) (Ioi 0) ∧
    (∫ z in Ioi 0, prophetTail μ d n z) = P μ d n := by
  let := hμ.1
  have hf := top_integrable (X:=fun _ : Fin n => μ) (fun _ => hμ) d
  have hn : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => μ)] (top d) :=
    .of_forall fun w => hd.trans <| le_csSup (((finite_range w).insert d).bddAbove) (mem_insert _ _)
  rw [show prophetTail μ d n = exceed (Measure.pi (fun _ : Fin n => μ)) (top d)
    from funext fun z => (exceed_top μ d z n).symm]
  exact ⟨exceed_integrable hf hn, (hf.integral_eq_integral_meas_lt hn).symm⟩

def flag (b z : ℝ) := if z < b then (1:ℝ) else 0

theorem flag_spec {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (flag b) (Ioi 0) ∧ (∫ z in Ioi 0, flag b z) = b := by
  have hf : Integrable (fun _ : ℝ => b) (Measure.dirac 0) := integrable_const _
  have hn : 0 ≤ᵐ[Measure.dirac (0:ℝ)] (fun _ => b) := .of_forall fun _ => hb
  have h : flag b = exceed (Measure.dirac (0:ℝ)) (fun _ => b) := by
    ext z
    unfold flag exceed
    split_ifs with h <;> simp [h]
  rw [h]
  exact ⟨exceed_integrable hf hn, by simpa [exceed] using (hf.integral_eq_integral_meas_lt hn).symm⟩

def empirical (y : Fin K → ℝ) : Law :=
  ENNReal.ofReal (1 / (K:ℝ)) • ∑ i, Measure.dirac (y i)

theorem empirical_integrable (y : Fin K → ℝ) (f : ℝ → ℝ) : Integrable f (empirical y) :=
  (integrable_finsetSum_measure.mpr (fun _ _ =>
    integrable_dirac (by simp))).smul_measure ENNReal.ofReal_ne_top

theorem empirical_integral (y : Fin K → ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂empirical y) = (∑ i, f (y i)) / K := by
  rw [empirical, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [smul_eq_mul, div_eq_inv_mul]

theorem empirical_offer (hK : 1 ≤ K) (hy : ∀ i, 0 ≤ y i) : Offer (empirical y) := by
  have h : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨⟨?_⟩, ?_, empirical_integrable y id⟩
  · simp only [empirical, smul_apply, smul_eq_mul, sum_apply,
      Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div,
      inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]
  · rw [ae_iff]
    simp [empirical, hy]

/-- First index with value strictly larger than the threshold, or K. -/
theorem list_cut (hy : Monotone y) (z : ℝ) :
    ∃ k ≤ K, ∀ i : Fin K, z < y i ↔ k ≤ i.val := by
  by_cases h : ∃ i : Fin K, z < y i
  · let S := Finset.univ.filter (fun i => z < y i)
    have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using h
    let j := S.min' hS
    have hj : z < y j := (Finset.mem_filter.mp (S.min'_mem hS)).2
    exact ⟨j.val,j.isLt.le,fun i =>
      ⟨fun hi => S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),
        fun hi => hj.trans_le (hy (show j ≤ i from hi))⟩⟩
  · exact ⟨K,le_rfl,fun i => iff_of_false (fun hi => h ⟨i,hi⟩) (not_le_of_gt i.isLt)⟩

theorem sum_tail {k : ℕ} (hk : k ≤ K) (f : ℕ → ℝ) :
    (∑ i : Fin K, if k ≤ i.val then f (i.val+1) - f i.val else 0) = f K - f k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if k ≤ j then f (j+1) - f j else 0),
    ← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_eq_zero (s:=Finset.range k) (fun i hi =>
      ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))), zero_add]
  rw [Finset.sum_congr rfl (g:=fun j => f (j+1) - f j) (fun i hi =>
    ite_eq_left (Finset.mem_Ico.mp hi).1)]
  exact Finset.sum_Ico_sub f hk

theorem empirical_tail {k : ℕ} {z : ℝ} (hk : k ≤ K) (hK : 1 ≤ K)
    (hz : ∀ i : Fin K, z < y i ↔ k ≤ i.val) :
    tprob (empirical y) z = 1 - (k:ℝ)/K := by
  have h : (0:ℝ) < K := by exact_mod_cast hK
  rw [tprob, ← integral_indicator_one measurableSet_Ioi, empirical_integral]
  have hs := sum_tail hk (fun i => (i:ℝ))
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at hs
  simp only [indicator_apply, mem_Ioi, Pi.one_apply, hz, hs]
  field_simp

/-- Probability that the largest of n independent uniform indices is i. -/
def largest (n : ℕ) (i : Fin K) :=
  (((i.val:ℝ)+1)/K)^n - ((i.val:ℝ)/K)^n

theorem largest_sum (hK : 1 ≤ K) {k : ℕ} (hk : k ≤ K) (n : ℕ) :
    (∑ i : Fin K, if k ≤ i.val then largest n i else 0) = 1 - ((k:ℝ)/K)^n := by
  have h : (0:ℝ) < K := by exact_mod_cast hK
  simpa only [largest, Nat.cast_add, Nat.cast_one, div_self h.ne', one_pow] using
    sum_tail hk (fun j => ((j:ℝ)/K)^n)

theorem largest_all (hK : 1 ≤ K) (hn : 1 ≤ n) :
    (∑ i : Fin K, largest n i) = 1 := by
  simpa [zero_pow (show n ≠ 0 by omega)] using largest_sum hK (Nat.zero_le K) n

theorem empirical_max (hK : 1 ≤ K) (hn : 1 ≤ n) (hy : Monotone y)
    (hy0 : ∀ i, 0 ≤ y i) (hd : 0 ≤ d) :
    P (empirical y) d n = ∑ i, largest n i * max d (y i) := by
  have ht (z : ℝ) : prophetTail (empirical y) d n z =
      ∑ i, largest n i * flag (max d (y i)) z := by
    unfold prophetTail
    split_ifs with h
    · simp [flag, lt_max_iff, h, largest_all hK hn]
    obtain ⟨k,hk,hz⟩ := list_cut hy z
    rw [empirical_tail hk hK hz, sub_sub_cancel]
    simp only [flag, lt_max_iff, h, false_or, hz, mul_ite, mul_zero, mul_one]
    exact (largest_sum hK hk n).symm
  rw [← (prophetTail_spec (empirical_offer hK hy0) hd n).2]
  simp_rw [ht]
  rw [integral_finsetSum _ (fun i _ =>
    (flag_spec (b:=max d (y i)) (le_max_of_le_left hd)).1.const_mul (largest n i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, (flag_spec (b:=max d (y i)) (le_max_of_le_left hd)).2]

theorem empirical_objective (p : LP K) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hp : p.feasible n) : p.objective n = n*p.a + P (empirical p.y) p.d n := by
  obtain ⟨hk,_,hd,hy,hyi,_⟩ := hp
  rw [empirical_max hK hn hy (fun i => (hyi i).1.1) hd.1]
  have h1 := largest_all hK hn
  have h2 := largest_sum hK hk n
  have he : (∑ i : Fin K, largest n i * max p.d (p.y i)) =
      (∑ i : Fin K, largest n i)*p.d -
      (∑ i : Fin K, if p.k ≤ i.val then largest n i else 0)*p.d +
      ∑ i : Fin K, if p.k ≤ i.val then largest n i * p.y i else 0 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.k ≤ i.val
    · simp [hi, max_eq_right ((hyi i).2.2 hi)]
    · simp [hi, max_eq_left ((hyi i).2.1 (lt_of_not_ge hi))]
  rw [he, h1, h2]
  unfold LP.objective largest
  ring

end Sharp.IID.Finite
