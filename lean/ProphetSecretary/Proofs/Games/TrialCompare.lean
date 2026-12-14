module

public import ProphetSecretary.Proofs.Games.TrialOperator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! Comparison for the integral equation with a fixed decision threshold. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow

variable {G : Game} {B K s M : ℝ} {S : State} {p f d e : Field}

private theorem remaining_mem (hs : s ∈ Ioc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    s*(1-t) ∈ Ioc (0:ℝ) 1 :=
  ⟨mul_pos hs.1 (sub_pos.mpr ht.2),
    (mul_le_of_le_one_right hs.1.le (sub_le_self 1 ht.1.le)).trans hs.2⟩

private theorem jump_bound (G : Game) (p : Field) (hs : s ∈ Ioc (0:ℝ) 1)
    (hM : 0 ≤ M) (hb : ∀ u ∈ Ioc (0:ℝ) 1, d S u - e S u ≤ M)
    (μ : Law) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂uniform.prod μ, jump G p d S s z - jump G p e S s z ≤
      exp (-(s*G.ν.real univ)*z.1) * M := by
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with z hz
  have hp := (exp_pos (-(s*G.ν.real univ)*z.1)).le
  have hD : 0 ≤ density G S s z.1 := mul_nonneg (pow_nonneg (sub_pos.mpr hz.2).le _) hp
  have hD' : density G S s z.1 ≤ exp (-(s*G.ν.real univ)*z.1) :=
    mul_le_of_le_one_left hp (pow_le_one₀ (sub_pos.mpr hz.2).le (sub_le_self 1 hz.1.le))
  rw [jump,jump,← mul_sub]
  refine (mul_le_mul_of_nonneg_left ?_ hD).trans (mul_le_mul_of_nonneg_right hD' hM)
  split
  · exact hb _ (remaining_mem hs hz)
  · simpa only [sub_zero] using hM

private theorem stream_bound (h : regular G B) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : Good G p d S s) (he : Good G p e S s)
    (hM : 0 ≤ M) (hb : ∀ u ∈ Ioc (0:ℝ) 1, d S u - e S u ≤ M) :
    (∫ z, jump G p d S s z ∂uniform.prod (ENNReal.ofReal s • G.ν)) -
      (∫ z, jump G p e S s z ∂uniform.prod (ENNReal.ofReal s • G.ν)) ≤
      (1-exp (-(G.ν.real univ))) * M := by
  let μ := ENNReal.ofReal s • G.ν
  have : IsFiniteMeasure μ := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2.2.2.1⟩
  let a := s*G.ν.real univ
  have hμ : μ.real univ = a := by
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hs.1.le]
  have hi : Integrable (fun t => exp (-a*t)) uniform := by
    exact (show Continuous (fun t : ℝ => exp (-a*t)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [← integral_sub hd.1 he.1]
  refine (integral_mono_ae (hd.1.sub he.1) (hi.mul_prod
    (show Integrable (fun _ => M) μ from integrable_const M)) (jump_bound G p hs hM hb μ)).trans ?_
  rw [integral_prod_mul (fun t => exp (-a*t)) (fun _ : ℝ => M),integral_const,smul_eq_mul,hμ]
  have hint : (-a) * (∫ t, exp (-a*t) ∂uniform) = exp (-a) - 1 := by
    rw [uniform,← intervalIntegral.integral_of_le zero_le_one,← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left,integral_exp,mul_one,mul_zero,exp_zero]
  have hlo : a ≤ G.ν.real univ := mul_le_of_le_one_left measureReal_nonneg hs.2
  rw [neg_mul] at hint
  rw [← mul_assoc, mul_comm _ a, show a * (∫ t, exp (-a*t) ∂uniform) = 1-exp (-a) by linarith]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hlo)) _) hM

private theorem step_bound (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active)
    (hs : s ∈ Ioc (0:ℝ) 1) (hd : Good G p d S s) (he : Good G p e S s)
    (hM : 0 ≤ M) (hb : ∀ u ∈ Ioc (0:ℝ) 1, d S u - e S u ≤ M)
    (hl : ∀ i ∈ S, ∀ u ∈ Ioc (0:ℝ) 1, d (S.erase i) u ≤ e (S.erase i) u) :
    step G p f d S s - step G p f e S s ≤ (1-exp (-(G.ν.real univ))) * M := by
  have hi (i : ℕ) (hi : i ∈ S) :
      (∫ z, jump G p d (S.erase i) s z ∂uniform.prod (G.law i)) ≤
        ∫ z, jump G p e (S.erase i) s z ∂uniform.prod (G.law i) := by
    have := (h.1.2.2.1 i (hS hi)).1.1
    refine integral_mono_ae (hd.2 i hi) (he.2 i hi) ?_
    filter_upwards [jump_bound G p hs le_rfl
      (fun u hu => sub_nonpos.mpr (hl i hi u hu)) (G.law i)] with z hz
    rw [mul_zero] at hz
    exact sub_nonpos.mp hz
  rw [step,step,add_sub_add_comm,add_sub_add_left_eq_sub]
  exact (add_le_of_nonpos_right (sub_nonpos.mpr (Finset.sum_le_sum hi))).trans
    (stream_bound h hs hd he hM hb)

/-- Every label jump leaves a strictly smaller state. Within a fixed
state only stream jumps propagate an error, and their total probability
is bounded away from one uniformly in the remaining time. -/
theorem compare (h : regular G B) {p f d e : Field} {A : State} (hA : (A : Set ℕ) ⊆ G.active)
    (hd : ∀ S ⊆ A, ∀ s ∈ Ioc (0:ℝ) 1, Good G p d S s ∧ |d S s| ≤ K ∧ d S s ≤ step G p f d S s)
    (he : ∀ S ⊆ A, ∀ s ∈ Ioc (0:ℝ) 1, Good G p e S s ∧ |e S s| ≤ K ∧ step G p f e S s ≤ e S s) :
    ∀ s ∈ Ioc (0:ℝ) 1, d A s ≤ e A s := by
  induction A using Finset.strongInductionOn
  case _ A ih =>
    have hl (i : ℕ) (hi : i ∈ A) : ∀ u ∈ Ioc (0:ℝ) 1, d (A.erase i) u ≤ e (A.erase i) u := by
      have hsub := Finset.erase_subset i A
      exact ih _ (Finset.erase_ssubset hi) (fun _ hx => hA (hsub hx))
        (fun S hS => hd S (hS.trans hsub)) (fun S hS => he S (hS.trans hsub))
    let X := (fun s => max (d A s - e A s) 0) '' Ioc (0:ℝ) 1
    have hb : BddAbove X := by
      refine ⟨max (K+K) 0,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      have hds := (hd A le_rfl s hs).2.1
      have hes := (he A le_rfl s hs).2.1
      exact max_le_max ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add hds hes))) le_rfl
    let M := sSup X
    have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
    have hmax (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : max (d A s - e A s) 0 ≤ M :=
      le_csSup hb ⟨s,hs,rfl⟩
    have hM : 0 ≤ M := (le_max_right _ _).trans (hmax 1 h1)
    have hdiff (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : d A s - e A s ≤ M :=
      (le_max_left _ _).trans (hmax s hs)
    have hcontr : M ≤ (1-exp (-(G.ν.real univ))) * M := by
      refine csSup_le ⟨_,1,h1,rfl⟩ ?_
      rintro _ ⟨s,hs,rfl⟩
      obtain ⟨hdg,_,hds⟩ := hd A le_rfl s hs
      obtain ⟨heg,_,hes⟩ := he A le_rfl s hs
      exact max_le ((sub_le_sub hds hes).trans (step_bound h hA hs hdg heg hM hdiff hl))
        (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))) hM)
    have hz : M ≤ 0 := by
      by_contra! hpos
      exact (mul_lt_of_lt_one_left hpos (sub_lt_self _ (exp_pos _))).not_ge hcontr
    exact fun s hs => sub_nonpos.mp ((hdiff s hs).trans hz)

end Sharp.PS.Trial
