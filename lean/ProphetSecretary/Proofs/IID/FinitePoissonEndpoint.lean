module

public import ProphetSecretary.Proofs.IID.FinitePoissonDefs
public import ProphetSecretary.Proofs.IID.LPList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! iid/finite-poisson-comparison.tex, the case p=1. Keep each ordinary
offer independently with probability r = 1-ε and replace it by zero
otherwise. The Bellman comparison and a one-sided layer-cake bound suffice
to pass to the limit r ↑ 1. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite

def thin (μ : Law) (r : ℝ) : Law :=
  ENNReal.ofReal r • μ + ENNReal.ofReal (1-r) • Measure.dirac 0

variable {μ : Law} {r d : ℝ}

theorem offer_thin (hμ : Offer μ) (hr : r ∈ Ioo (0:ℝ) 1) : Offer (thin μ r) := by
  have := hμ.1
  refine ⟨⟨?_⟩,ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hμ.2.1 _,
    Measure.ae_smul_measure (by simp) _⟩,
    (hμ.2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)⟩
  simp only [thin,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add hr.1.le (sub_nonneg.mpr hr.2.le),add_sub_cancel,ENNReal.ofReal_one]

theorem thin_tail (μ : Law) (r : ℝ) (hd : 0 ≤ d) :
    thin μ r (Ioi d) = ENNReal.ofReal r * μ (Ioi d) := by
  simp [thin, Measure.dirac_apply' _ measurableSet_Ioi,hd]

theorem step_thin (hμ : Offer μ) (hr : r ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    step (thin μ r) z ≤ step μ z := by
  have := hμ.1
  have h0 : max 0 z ≤ step μ z := by
    have hh := integral_mono_ae (integrable_const (max (0:ℝ) z)) (step_integrable hμ z)
      (hμ.2.1.mono fun _ hx => max_le_max hx le_rfl)
    simpa [step] using hh
  rw [step,thin,integral_add_measure
    ((step_integrable hμ z).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal hr.1.le,ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2.le),
    smul_eq_mul,smul_eq_mul]
  change r * step μ z + (1-r)*max 0 z ≤ step μ z
  linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hr.2.le)]

theorem online_thin (hμ : Offer μ) (hr : r ∈ Ioo (0:ℝ) 1) (d : ℝ) (n : ℕ) :
    V (thin μ r) n ≤ V μ n ∧ U (thin μ r) d n ≤ U μ d n := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    have hv : V (thin μ r) (k+1) ≤ V μ (k+1) :=
      (step_thin hμ hr _).trans (step_mono hμ ih.1)
    refine ⟨hv,?_⟩
    rw [U,U]
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left ((step_thin hμ hr _).trans (step_mono hμ ih.2)) (by positivity))
      (max_le_max le_rfl hv)) (by positivity)

/-- At any threshold the probability of at least one success falls
by at most a factor r. This is stronger than retaining all n draws. -/
theorem success_thin (hr : r ∈ Ioo (0:ℝ) 1) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (n : ℕ) : r * (1-(1-p)^n) ≤ 1 - (1-r*p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ 1-p := sub_nonneg.mpr hp.2
    have h2 : r*p ≤ p := mul_le_of_le_one_left hp.1 hr.2.le
    have h3 := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (h2.trans hp.2))
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 1)
      (mul_nonneg hr.1.le (sub_nonneg.mpr (pow_le_one₀ (n:=n) h1 (sub_le_self 1 hp.1))))
    rw [pow_succ,pow_succ]
    linarith only [h3,h4]

theorem prophet_thin (hμ : Offer μ) (hr : r ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ d) (n : ℕ) :
    r * P μ d n ≤ P (thin μ r) d n := by
  obtain ⟨hi,he⟩ := prophetTail_spec hμ hd n
  obtain ⟨hj,hf⟩ := prophetTail_spec (offer_thin hμ hr) hd n
  rw [← he,← hf,← integral_const_mul]
  apply integral_mono_ae (hi.integrable.const_mul r) hj
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have ht : tprob (thin μ r) z = r * tprob μ z := by
    rw [tprob,tprob,measureReal_def,measureReal_def,thin_tail _ _ (le_of_lt hz),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.1.le]
  simp only [prophetTail,ht]
  split
  · simpa using hr.2.le
  · exact success_thin hr (tprob_unit hμ z) n

theorem positive_case {n : ℕ} (h : Interior n) (hd : 0 ≤ d) (hμ : Offer μ)
    (hs : ∀ᵐ x ∂μ, x = 0 ∨ d < x) (hp : 0 < μ (Ioi d)) :
    CP * P μ d n ≤ U μ d n := by
  have := hμ.1
  rcases le_total CP 0 with hc|hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (hd.trans (P_ge hμ d n))).trans
      (U_nonneg _ hd _)
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), CP * (r * P μ d n) ≤ U μ d n := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have ha : ∀ᵐ x ∂thin μ r, x = 0 ∨ d < x :=
      ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hs _,Measure.ae_smul_measure (by simp) _⟩
    have hb : thin μ r (Ioi d) ∈ Ioo (0:ℝ≥0∞) 1 := by
      rw [thin_tail _ _ hd]
      refine ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr.1).ne' hp.ne',?_⟩
      exact lt_of_le_of_lt (mul_le_of_le_one_right' prob_le_one)
        (by simpa using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hr.2)
    exact (mul_le_mul_of_nonneg_left (prophet_thin hμ hr hd n) hc).trans
      ((h d _ hd (offer_thin hμ hr) ha hb.1 hb.2).trans (online_thin hμ hr d n).2)
  have ht : Continuous (fun r : ℝ => CP * (r * P μ d n)) := by fun_prop
  simpa using le_of_tendsto (ht.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto he

theorem endpoint (n : ℕ) (hn : 2 ≤ n) (h : Interior n) : CP ≤ cn n := by
  have hn' : 1 ≤ n := by omega
  rw [reduce_inf n hn',reducedFinite]
  apply le_csInf
  · obtain ⟨hp,_⟩ := constant_example n hn'
    exact ⟨_,0,Measure.dirac 1,le_rfl,dirac_offer zero_le_one,by simp,by simp,
      hp.symm ▸ zero_lt_one,rfl⟩
  rintro _ ⟨d,μ,hd,hμ,hs,hp,hP,rfl⟩
  apply (le_div_iff₀ hP).mpr
  rw [prophet_eq n hd hμ,secretary_eq n hd hμ]
  exact positive_case h hd hμ hs hp

end Sharp.IID.FinitePoisson
