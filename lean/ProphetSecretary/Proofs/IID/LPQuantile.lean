module

public import ProphetSecretary.Proofs.IID.LPList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! ps/finite-horizons.tex, “Rational linear programs and algebraicity”.
Second step of Proposition prop:lp. The lower quantile approximation is expressed with tails. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}

variable {m : ℝ}

/-- The capped lower quantile at i/K expressed using strict tails.
Adjoining zero treats the leftmost interval and laws with an atom at zero. -/
def qSet (μ : Law) (m : ℝ) (i : Fin K) : Set ℝ :=
  insert 0 {z | z ∈ Icc 0 m ∧ 1 - (i.val:ℝ)/K < tprob μ z}

def quantile (μ : Law) (m : ℝ) (i : Fin K) := sSup (qSet μ m i)

theorem qSet_le (μ : Law) (hm : 0 ≤ m) (i : Fin K) : m ∈ upperBounds (qSet μ m i) := by
  rintro z (rfl | ⟨hz,_⟩)
  · exact hm
  · exact hz.2

theorem quantile_mem (μ : Law) (hm : 0 ≤ m) (i : Fin K) :
    quantile μ m i ∈ Icc 0 m :=
  ⟨le_csSup ⟨m, qSet_le μ hm i⟩ (mem_insert _ _),
    csSup_le (insert_nonempty _ _) (fun _ hz => qSet_le μ hm i hz)⟩

theorem quantile_mono (μ : Law) (hm : 0 ≤ m) (K : ℕ) :
    Monotone (quantile (K:=K) μ m) := by
  intro i j hij
  apply csSup_le_csSup ⟨m, qSet_le μ hm j⟩ (insert_nonempty _ _)
  rintro z (rfl | ⟨hz,h⟩)
  · exact mem_insert _ _
  · exact Or.inr ⟨hz,lt_of_le_of_lt (sub_le_sub_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hij) (by positivity)) _) h⟩

/-- At each reward level the lower list underestimates the tail mass by
at most one slot. Levels equal to a slot value may be omitted in integration. -/
theorem quantile_tails (hμ : Offer μ) (hm : 0 ≤ m) (hK : 1 ≤ K) :
    ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
      tprob (empirical (quantile (K:=K) μ m)) z ≤ tprob μ z ∧
      (m ≤ z → tprob (empirical (quantile (K:=K) μ m)) z = 0) ∧
      (z < m → tprob μ z ≤ tprob (empirical (quantile (K:=K) μ m)) z + 1/K) := by
  have hh : (0:ℝ) < K := by exact_mod_cast hK
  have hae : ∀ᵐ z ∂volume, ∀ i : Fin K, z ≠ quantile μ m i := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae] with z hz hne
  change 0 < z at hz
  obtain ⟨k,hk,hz'⟩ := list_cut (quantile_mono μ hm K) z
  rw [empirical_tail hk hK hz']
  refine ⟨?_,?_,?_⟩
  · rcases hk.eq_or_lt with rfl | hk'
    · simpa [div_self hh.ne'] using (tprob_unit hμ z).1
    let i : Fin K := ⟨k,hk'⟩
    obtain ⟨w,hw,hwz⟩ := exists_lt_of_lt_csSup (s:=qSet μ m i) (insert_nonempty _ _)
      ((hz' i).mpr le_rfl)
    rcases hw with rfl | ⟨_,h⟩
    · exact (hz.not_gt hwz).elim
    · exact h.le.trans (tprob_anti hμ hwz.le)
  · intro hmz
    have he : k = K := by
      by_contra! h
      let i : Fin K := ⟨k,by omega⟩
      exact ((hz' i).mpr le_rfl).not_ge ((quantile_mem μ hm i).2.trans hmz)
    rw [he, div_self hh.ne', sub_self]
  · intro hzm
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_div, sub_zero]
      exact (tprob_unit hμ z).2.trans (le_add_of_nonneg_right (by positivity))
    | succ k =>
      let i : Fin K := ⟨k,hk⟩
      have hl : quantile μ m i < z :=
        lt_of_le_of_ne (le_of_not_gt (fun he => (Nat.not_succ_le_self k) ((hz' i).mp he)))
          (hne i).symm
      have hu : tprob μ z ≤ 1 - (k:ℝ)/K := by
        by_contra! h
        exact hl.not_ge (le_csSup ⟨m,qSet_le μ hm i⟩ (Or.inr ⟨⟨hz.le,hzm.le⟩,h⟩))
      rw [Nat.cast_succ, add_div]
      linarith

theorem tail_step (hμ : Offer μ) (hd : 0 ≤ d) :
    IntegrableOn (prophetTail μ d 1) (Ioi 0) ∧
    (∫ z in Ioi 0, prophetTail μ d 1 z) = step μ d := by
  rw [← P_one d hμ]
  exact prophetTail_spec hμ hd 1

/-- The expected excess above the cap is step μ m - m. For every
continuation value below m, it exactly compensates the tail removed by
capping, while lower quantile rounding can only decrease the update. -/
theorem quantile_step (hμ : Offer μ) (hm : 0 ≤ m) (hK : 1 ≤ K)
    (hd : d ∈ Icc 0 m) :
    step μ m - m + step (empirical (quantile (K:=K) μ m)) d ≤ step μ d := by
  have hν := empirical_offer (K:=K) hK fun i => (quantile_mem μ hm i).1
  obtain ⟨hi,he⟩ := tail_step hμ hm
  obtain ⟨hi',he'⟩ := tail_step hν hd.1
  obtain ⟨hj,hj'⟩ := flag_spec hm
  obtain ⟨hl,hl'⟩ := tail_step hμ hd.1
  have h : (fun z => (prophetTail μ m 1 z - flag m z) +
      prophetTail (empirical (quantile (K:=K) μ m)) d 1 z) ≤ᵐ[volume.restrict (Ioi 0)]
      prophetTail μ d 1 := by
    filter_upwards [quantile_tails hμ hm hK] with z hz
    simp only [prophetTail, pow_one, sub_sub_cancel, flag]
    by_cases h : z < m
    · by_cases h' : z < d <;> simp [h, h', hz.1]
    · simp [h, not_lt.mpr (hd.2.trans (not_lt.mp h)), hz.2.1 (not_lt.mp h)]
  have hs := integral_mono_ae ((hi.sub hj).add hi') hl h
  rw [integral_add' (hi.sub hj) hi', integral_sub' hi hj, he, hj', he', hl'] at hs
  exact hs

theorem tail_lipschitz {u v e : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) (h : u ≤ v + e) (n : ℕ) :
    1 - (1-u)^n ≤ 1 - (1-v)^n + n*e := by
  have hv' : 0 ≤ 1-v := sub_nonneg.mpr hv.2
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (1-u)^n ≤ 1 := pow_le_one₀ hu' (sub_le_self _ hu.1)
    have h1 := mul_le_mul_of_nonneg_left (show (1-v) - (1-u) ≤ e by linarith)
      (pow_nonneg hu' n)
    have h2 := mul_le_mul_of_nonneg_right (show (1-v)^n - (1-u)^n ≤ n*e by linarith) hv'
    have h3 := mul_le_of_le_one_left he hn
    have h4 := mul_le_of_le_one_right (show 0 ≤ (n:ℝ)*e by positivity) (sub_le_self (1:ℝ) hv.1)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith

/-- Integrating the two losses gives n times the mean excess and at
most n/K times the cap. -/
theorem quantile_prophet (hμ : Offer μ) (hm : 0 ≤ m) (hK : 1 ≤ K)
    (hd : d ∈ Icc 0 m) (n : ℕ) :
    P μ d n ≤ n*(step μ m-m) + P (empirical (quantile (K:=K) μ m)) d n + (n:ℝ)/K*m := by
  let ν := empirical (quantile (K:=K) μ m)
  have hν : Offer ν := empirical_offer hK fun i => (quantile_mem μ hm i).1
  obtain ⟨hi,he⟩ := tail_step hμ hm
  obtain ⟨hi',he'⟩ := prophetTail_spec hν hd.1 n
  obtain ⟨hj,hj'⟩ := flag_spec hm
  obtain ⟨hl,hl'⟩ := prophetTail_spec hμ hd.1 n
  have h : prophetTail μ d n ≤ᵐ[volume.restrict (Ioi 0)] (fun z =>
      (n:ℝ) * ((prophetTail μ m 1 - flag m) z) + prophetTail ν d n z +
      (n:ℝ)/K * flag m z) := by
    filter_upwards [quantile_tails hμ hm hK] with z hz
    simp only [prophetTail, pow_one, sub_sub_cancel, flag, Pi.sub_apply]
    by_cases h : z < m
    · simp only [ite_eq_left h, sub_self, mul_zero, zero_add, mul_one]
      by_cases h' : z < d
      · simp only [ite_eq_left h']
        exact le_add_of_nonneg_right (by positivity)
      · simp only [ite_eq_right h']
        simpa [div_eq_mul_inv] using tail_lipschitz (tprob_unit hμ z) (tprob_unit hν z)
          (by positivity : 0 ≤ 1/(K:ℝ)) (hz.2.2 h) n
    · have h' := not_lt.mpr (hd.2.trans (not_lt.mp h))
      have ht : tprob ν z = 0 := hz.2.1 (not_lt.mp h)
      simp only [ite_eq_right h, ite_eq_right h', ht, sub_zero, one_pow, sub_self, mul_zero, add_zero]
      simpa using tail_lipschitz (tprob_unit hμ z) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
        (tprob_unit hμ z).1 (by simp) n
  have hs := integral_mono_ae hl ((((hi.sub hj).const_mul (n:ℝ)).add hi').add
    (hj.const_mul ((n:ℝ)/K))) h
  rw [integral_add' (((hi.sub hj).const_mul _).add hi') (hj.const_mul _),
    integral_add' ((hi.sub hj).const_mul _) hi', integral_const_mul, integral_const_mul,
    integral_sub' hi hj, he, hj', he', hl'] at hs
  exact hs

end Sharp.IID.Finite
