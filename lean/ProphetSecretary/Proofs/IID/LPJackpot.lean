module

public import ProphetSecretary.Proofs.IID.LPList
public import ProphetSecretary.Proofs.Finite.Half
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! ps/finite-horizons.tex, “Rational linear programs and algebraicity”.
First step of Proposition prop:lp. A finite jackpot already gives a one-sided Bellman bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}

def jackpot (μ : Law) (p J : ℝ) : Law :=
  ENNReal.ofReal (1-p) • μ + ENNReal.ofReal p • Measure.dirac J

variable {p J : ℝ}

theorem jackpot_offer (hμ : Offer μ) (hp : p ∈ Icc (0:ℝ) 1) (hJ : 0 ≤ J) :
    Offer (jackpot μ p J) := by
  let := hμ.1
  refine ⟨⟨?_⟩, ?_, (hμ.2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)⟩
  · simp [jackpot, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]
  · have h := hμ.2.1
    rw [ae_iff] at h ⊢
    simp only [not_le] at h
    simp [jackpot, h, hJ]

theorem jackpot_step (hμ : Offer μ) (hp : p ∈ Icc (0:ℝ) 1) (hJ : 0 ≤ J)
    {z : ℝ} (hz : 0 ≤ z) :
    step (jackpot μ p J) z ≤ p*J + step μ z := by
  unfold step jackpot
  rw [integral_add_measure ((step_integrable hμ z).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1,
    smul_eq_mul, smul_eq_mul]
  have h : max J z ≤ J + step μ z := max_le
    (le_add_of_nonneg_right (step_nonneg μ hz)) ((le_step hμ z).trans (le_add_of_nonneg_left hJ))
  have hh := mul_le_mul_of_nonneg_left h hp.1
  unfold step at hh
  linarith

theorem jackpot_tail (hμ : Offer μ) (hp : p ∈ Icc (0:ℝ) 1) (z : ℝ) :
    tprob (jackpot μ p J) z = (1-p) * tprob μ z + p * flag J z := by
  let := hμ.1
  unfold tprob jackpot
  rw [measureReal_add_apply
      (by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
      (by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), Measure.real_def, Measure.real_def, Measure.real_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  by_cases hz : z < J <;> simp [flag, hz]

theorem jackpot_prophet (hμ : Offer μ) (hp : p ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (hy : ∀ᵐ x ∂μ, x ≤ J) (hdJ : d ≤ J) (n : ℕ) :
    P (jackpot μ p J) d n = (1-p)^n * P μ d n + (1 - (1-p)^n)*J := by
  have ht (z : ℝ) : prophetTail (jackpot μ p J) d n z =
      (1-p)^n * prophetTail μ d n z + (1 - (1-p)^n)*flag J z := by
    unfold prophetTail
    rw [jackpot_tail hμ hp]
    by_cases hz : z < d
    · simp [flag, hz, hz.trans_le hdJ]
    by_cases h : z < J
    · simp only [flag, ite_eq_right hz, ite_eq_left h, mul_one]
      rw [show 1 - ((1-p)*tprob μ z + p) = (1-p)*(1-tprob μ z) by ring, mul_pow]
      ring
    · have h0 : tprob μ z = 0 := by
        have h' : ∀ᵐ x ∂μ, x ≤ z := hy.mono fun _ hx => hx.trans (le_of_not_gt h)
        rw [ae_iff] at h'
        simp only [not_le] at h'
        change μ (Ioi z) = 0 at h'
        rw [tprob, Measure.real_def, h', ENNReal.toReal_zero]
      simp [flag, h0, hz, h]
  have hu := prophetTail_spec hμ hd n
  have hJ := flag_spec (hd.trans hdJ)
  rw [← (prophetTail_spec (jackpot_offer hμ hp (hd.trans hdJ)) hd n).2]
  simp_rw [ht]
  rw [integral_add (hu.1.const_mul _) (hJ.1.const_mul _), integral_const_mul,
    integral_const_mul, hu.2, hJ.2]

/-- Comparison with an arbitrary pair of upper bounds on the Bellman recursion. -/
theorem recursion_upper {v u : ℕ → ℝ} (hμ : Offer μ)
    (hv : v 0 = 0) (hu : u 0 = d)
    (h : ∀ j < n, step μ (v j) ≤ v (j+1) ∧
      ((j:ℝ)+1) * step μ (u j) + max d (v (j+1)) ≤ ((j:ℝ)+2) * u (j+1)) :
    V μ n ≤ v n ∧ U μ d n ≤ u n := by
  induction n with
  | zero => simp [V, U, hu, hv]
  | succ j ih =>
    obtain ⟨hv',hu'⟩ := ih (fun i hi => h i (by omega))
    have hh := h j (by omega)
    have hv'' : V μ (j+1) ≤ v (j+1) := (step_mono hμ hv').trans hh.1
    refine ⟨hv'', ?_⟩
    rw [U, div_le_iff₀ (by positivity), mul_comm (u _)]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (step_mono hμ hu') (by positivity))
      (max_le_max le_rfl hv'')) hh.2

theorem cn_mul_P_le (hd : 0 ≤ d) (hμ : Offer μ) (n : ℕ) :
    cn n * P μ d n ≤ U μ d n := by
  by_cases hp : 0 < P μ d n
  · have he := prophet_eq n hd hμ
    exact he ▸ cn_le n hd hμ (he.symm ▸ hp)
  · exact (mul_nonpos_of_nonneg_of_nonpos (cn_nonneg _) (not_lt.mp hp)).trans (U_nonneg n hd μ)

/-- The jackpot argument applies to any capped law, hence also to finite laws
with unequal probabilities. The Bellman update for a finite jackpot is already
bounded by the limiting update, so only the prophet's value needs a limit. -/
theorem capped_bound {v u : ℕ → ℝ} (hμ : Offer μ) (hd : d ∈ Icc (0:ℝ) 1)
    (hy : ∀ᵐ x ∂μ, x ≤ 1) (ha : 0 ≤ a)
    (hv : v 0 = 0) (hu : u 0 = d) (hun : u n ≤ 1)
    (h : ∀ j < n, a + step μ (v j) ≤ v (j+1) ∧
      ((j:ℝ)+1) * (a + step μ (u j)) + max d (v (j+1)) ≤ ((j:ℝ)+2) * u (j+1)) :
    cn n * (n*a + P μ d n) ≤ 1 := by
  have aux {ν : Law} (hν : Offer ν) (hst : ∀ z ≥ 0, step ν z ≤ a + step μ z) :
      cn n * P ν d n ≤ 1 := by
    have hpos (j : ℕ) (hj : j ≤ n) : 0 ≤ v j ∧ 0 ≤ u j := by
      induction j with
      | zero => rw [hv, hu]; exact ⟨le_rfl,hd.1⟩
      | succ j ih =>
        obtain ⟨hv',hu'⟩ := ih (by omega)
        have hh := h j hj
        refine ⟨(add_nonneg ha (step_nonneg μ hv')).trans hh.1, ?_⟩
        apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < j+2 by positivity)
        exact le_trans (add_nonneg (mul_nonneg (by positivity)
          (add_nonneg ha (step_nonneg μ hu'))) (le_max_of_le_left hd.1)) hh.2
    refine (cn_mul_P_le hd.1 hν n).trans ((recursion_upper hν hv hu ?_).2.trans hun)
    intro j hj
    obtain ⟨hv',hu'⟩ := hpos j hj.le
    exact ⟨(hst _ hv').trans (h j hj).1, le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hst _ hu') (by positivity)) _) (h j hj).2⟩
  rcases ha.eq_or_lt with h0 | h0
  · simpa [← h0] using aux hμ (by simp [← h0])
  let g := fun p : ℝ => cn n * ((1-p)^n * P μ d n +
    (∑ i ∈ Finset.range n, (1-p)^i)*a)
  have he : ∀ᶠ p in 𝓝[>] (0:ℝ), g p ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < min a 1 by positivity))] with p hp hp'
    change 0 < p at hp
    change p < min a 1 at hp'
    have hpp : p ∈ Icc (0:ℝ) 1 := ⟨hp.le, (lt_min_iff.mp hp').2.le⟩
    have hJ : 1 ≤ a / p := (one_le_div hp).mpr (lt_min_iff.mp hp').1.le
    have hJ0 := zero_le_one.trans hJ
    have hb := aux (jackpot_offer hμ hpp hJ0) (fun z hz => by
      simpa only [mul_div_cancel₀ _ hp.ne'] using jackpot_step hμ hpp hJ0 hz)
    rw [jackpot_prophet hμ hpp hd.1 (hy.mono fun _ hx => hx.trans hJ) (hd.2.trans hJ)] at hb
    have hgeom : 1 - (1-p)^n = (∑ i ∈ Finset.range n, (1-p)^i)*p := by
      linarith [geom_sum_mul (1-p) n]
    rw [hgeom, mul_assoc, mul_div_cancel₀ _ hp.ne'] at hb
    exact hb
  have hg : Continuous g := by unfold g; fun_prop
  have hl := le_of_tendsto (hg.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto he
  simpa [g, add_comm] using hl

theorem cn_pos (n : ℕ) : 0 < cn n :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (PS.Finite.half_c.trans (PS.Finite.c_le_cn n))

theorem objective_le (p : LP K) (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : p.feasible n) :
    p.objective n ≤ (cn n)⁻¹ := by
  rw [← one_div, le_div_iff₀ (cn_pos _), mul_comm, empirical_objective p hK hn hp]
  obtain ⟨_,ha,hd,_,hyi,hv,hu,hun,h⟩ := hp
  refine capped_bound (empirical_offer hK (y:=p.y) fun i => (hyi i).1.1) hd ?_ ha.1 hv hu hun ?_
  · rw [ae_iff]
    simp [empirical, fun i => (hyi i).1.2]
  · intro j hj
    simpa only [step, empirical_integral, LP.update] using h j hj

theorem one_feasible (n K : ℕ) (hK : 1 ≤ K) :
    ∃ p : LP K, p.feasible n ∧ 1 = p.objective n := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨⟨fun _ => 0, K, 1, 0, fun _ => 0, fun _ => 1⟩, ?_, ?_⟩
  · simp [LP.feasible, monotone_const, LP.update, div_self hk.ne', add_assoc, one_add_one_eq_two]
  · simp [LP.objective, div_self hk.ne']

theorem omega_le_inv (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Ω n K ≤ (cn n)⁻¹ := by
  refine csSup_le ⟨1,one_feasible n K hK⟩ ?_
  rintro _ ⟨p,hp,rfl⟩
  exact objective_le p hn hK hp

theorem objective_le_omega (p : LP K) (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : p.feasible n) :
    p.objective n ≤ Ω n K := by
  refine le_csSup ⟨(cn n)⁻¹,?_⟩ ⟨p,hp,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact objective_le q hn hK hq

theorem one_le_omega (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) : 1 ≤ Ω n K := by
  obtain ⟨p,hp,h⟩ := one_feasible n K hK
  exact h.trans_le (objective_le_omega p hn hK hp)

end Sharp.IID.Finite
