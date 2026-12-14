module

public import ProphetSecretary.Trials
public import ProphetSecretary.Proofs.Extremal
public import ProphetSecretary.Proofs.Windows
public import ProphetSecretary.Proofs.Games.Moment
public import ProphetSecretary.Proofs.Games.MomentVariance
public import ProphetSecretary.Proofs.Games.WindowGuarantees
public import ProphetSecretary.Proofs.Games.MassReduction
public import ProphetSecretary.Proofs.Games.MassExclusion
public import ProphetSecretary.Proofs.Games.FirstFormula
public import ProphetSecretary.Proofs.Games.FirstFinite
public import ProphetSecretary.Proofs.Games.FirstLimit
public import ProphetSecretary.Proofs.Games.TrialSurvival
public import ProphetSecretary.Proofs.Games.TrialContact
public import ProphetSecretary.Proofs.Games.TrialCutoff
public import ProphetSecretary.Proofs.Games.TrialRestore
public import ProphetSecretary.Proofs.Games.RaiseFinal
public import ProphetSecretary.Proofs.Games.PercentileFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.PS

/-- ps/lift.tex:51 · lemma lem:survival -/
theorem conditional_survival (G : Game) (hb : ∃ B, G.bounded B) (hJ : G.J = 1)
    (hν : G.finiteCount) (he : 0 ≤ G.bonus) (j : ℕ) (hj : j ∈ G.indices)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    G.expiryProb ≤ G.α j ∧ (G.Extremal → G.expiryProb = 1-c) ∧
    ∀ A : Set (ℕ → Bool), MeasurableSet A →
      G.α j * prob G.sample (fun ω => G.observedPending j t ω ∈ A) ≤
        prob G.sample (fun ω => G.observedPending j t ω ∈ A ∧ G.H j t ω) := by
  exact survival_verified G hb hJ hν he j hj t ht

/-- ps/lift.tex:134 · lemma lift:restore -/
theorem restore (G F : Game) (σ : ℕ → Law) (h : G.restores F σ) :
    c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*F.Tadd σ ≤ F.V := by
  exact restore_verified G F σ h

/-- ps/lift.tex:291 · lemma lift:two -/
theorem raise_bounds (E : Normal) (h : E.valid) (i : ℕ) (hi : i ∈ E.G.active)
    (y : ℝ) (hy : 0 < y) (hs : supports (E.G.law i) y) (hne : i = 0 → E.a < y) :
    let G := E.G
    let Δ := (G.raised i y).V - G.V
    let σ := G.erased i y
    (1-c) * G.trialSum σ (fun j x => (1-G.meanTime i j x)*G.integratedGain i j x) ≤ Δ ∧
    Δ ≤ (G.law i).real (Iio y) / G.beat i y * G.trialSum σ (G.integratedGain i) := by
  have hr := (selection E.G h.1).1 (i+1) (Or.inr ⟨i,hi,rfl⟩) y hy
  have hc := (by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1
  exact Raise.bounds (Raise.setup h hi hy hs hc (hr.1.trans_le hr.2)) h.1
    (first_bound.2.1.trans_lt (first_bound.2.2.trans (by norm_num)))

/-- ps/lift.tex:16 · lemma lem:rank -/
theorem percentile (E : Normal) (h : E.valid) (i : ℕ) (hi : i ∈ E.G.active)
    (y : ℝ) (hy : 0 < y) (hs : supports (E.G.law i) y) (hne : i ≠ 0 ∨ y ≠ E.d) :
    let f := E.G.beat i y
    f * max 0.150 (0.277/(1+1.085*f)) ≤ (E.G.law i).real (Iio y) := by
  refine Percentile.verified h hi hy hs hne ((by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1)
    (first_bound.2.1.trans_lt (first_bound.2.2.trans_le (by norm_num))) ?_
  intro t ht
  have hr := (selection E.G h.1).1 (i+1) (Or.inr ⟨i,hi,rfl⟩) t ht
  exact hr.1.trans_le hr.2

/-- ps/win.tex:16 · theorem thm:windows -/
theorem window_guarantees : 0.72 ≤ c ∧
    ∀ E : Normal, E.valid → E.q ∈ Ioc 0 0.52205 → (0.25 ≤ E.q → 0.45*E.q ≤ E.p) →
      0.72263539 * E.G.P ≤ E.G.V := by
  exact Window.guarantees percentile Windows.finite_windows

/-- ps/contact.tex:9 · lemma lem:contact -/
theorem contact (E : Normal) (h : E.valid) :
    (∀ j ∈ E.ordinary.indices, 0 < E.G.marks j {E.a} →
      E.contactError j = 0 ∧ E.meanPrice j E.a = E.d) ∧
    ((∀ j ∈ E.ordinary.indices, E.G.marks j {E.a} = 0) →
      ∀ (j : ℕ → ℕ) (y : ℕ → ℝ), (∀ n, j n ∈ E.ordinary.indices ∧
        0 < y n ∧ supports (E.G.marks (j n)) (y n)) →
      Antitone y → Tendsto y atTop (𝓝 E.a) →
      Tendsto (fun n => E.contactError (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n => E.meanPrice (j n) (y n)) atTop (𝓝 E.d)) := by
  exact contact_verified E h

/-- ps/cap.tex:59 · lemma lem:first -/
theorem first_offer (E : Normal) (h : E.G.finiteUnit) (S : Set ℕ) (hS : S ⊆ E.G.active)
    (s : ℝ) (hs : s ∈ Ioc 0 1) (hd : 0 ≤ E.d) (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    let F := E.G.subset S s
    let w := F.value firstPositive
    w-E.d = (E.generating S s 1)⁻¹ * (E.B S s-E.d) ∧
    pos (E.d-F.V) = pos (E.d-w) := by
  have hw : ∀ T ⊆ E.G.active, ∀ t ∈ Ioc (0:ℝ) 1,
      (∀ i ∈ T, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
      let H := E.G.subset T t
      H.value firstPositive-E.d = (E.generating T t 1)⁻¹*(E.B T t-E.d) :=
    fun _ hT _ ht hl' => First.formula h hT ht hd hν hl'
  exact ⟨hw S hS s hs hl,First.first_limit h hd hν hw
    (First.finite_optimal h hd hν hw) S hS s hs hl⟩

/-- ps/cap.tex:163 · lemma lem:cutoff -/
theorem cutoff (E : Normal) (h : E.valid) (hd : E.d ≤ 1) (δ : ℝ)
    (hδ : δ ∈ Icc 0 (min E.d (1/2))) (hK : δ + E.rate*(E.d+δ)/2 ≤ E.KO) :
    c*E.q ≤ E.cutoffTime ∧ E.cutoffTime ≤ E.d*(1-δ)+max E.d (1/2)*δ^2 := by
  exact cutoff_verified E h hd δ hδ hK

/-- ps/cap.tex:270 · lemma lem:mass -/
theorem minimum_mass (E : Normal) (h : E.valid) (hq : E.q ∈ Icc 0.25 0.52205) :
    0.45*E.q ≤ E.p := by
  exact Mass.of_exclusion h hq window_guarantees.1 Mass.exclusion_verified

theorem maximum_nonneg (S : Set Event) : 0 ≤ maximum S := by
  unfold maximum
  by_cases hb : BddAbove (insert (0 : ℝ) (amount '' S))
  · exact le_csSup hb (mem_insert _ _)
  · exact le_of_eq (Real.sSup_of_not_bddAbove hb).symm

theorem prophet_pos_of_extremal {G : Game} (h : G.Extremal) : 0 < G.P :=
  add_pos_of_pos_of_nonneg h.2.1 (integral_nonneg (fun _ => maximum_nonneg _))

/-- The order-ten partial sum used in ps/intro.tex. -/
theorem rate_exp_bound : 1 < 0.52205 * exp 0.65 := by
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (x := 0.65) (by norm_num) 11) (by norm_num : (0:ℝ) ≤ 0.52205))
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- ps/cap.tex:412 · corollary cap:remaining -/
theorem remaining_rates (E : Normal) (h : E.valid) :
    0.52205 < E.q ∧ E.rate ∈ Ioo 0 0.65 := by
  obtain ⟨he,_,_,_,_,_,_,_,_,_,⟨hq0,hq1⟩,_⟩ := id h
  have hq : 0.52205 < E.q := by
    by_contra! hsmall
    have hw := window_guarantees.2 E h ⟨hq0,hsmall⟩
      (fun h25 => minimum_mass E h ⟨h25,hsmall⟩)
    rw [he.2.2] at hw
    exact (Finite.c_le_C.trans_lt restricted_stream.1).not_ge
      ((mul_le_mul_iff_left₀ (prophet_pos_of_extremal he)).mp hw)
  refine ⟨hq, neg_pos.mpr (Real.log_neg hq0 hq1), ?_⟩
  rw [Normal.rate, neg_lt, Real.lt_log_iff_exp_lt hq0, Real.exp_neg, inv_lt_iff_one_lt_mul₀
    (Real.exp_pos _)]
  exact rate_exp_bound.trans (mul_lt_mul_of_pos_right hq (Real.exp_pos _))

/-- ps/cap.tex:436 · lemma lem:moment -/
theorem truncated_moment (E : Normal) (h : E.valid) :
    (∀ A : Set Sample, MeasurableSet A → 0 < E.G.sample.real A →
      let β := E.G.sample.real A
      sqrt (1+c*β^2/(1-c))-1 ≤ ∫ ω in A, E.G.M ω ∂E.G.sample) ∧
    c/sqrt (1-c) ≤ E.G.V ∧ 1.3606 < c/sqrt (1-c) ∧ E.G.V < 1.93 ∧
    E.rate ∈ Ioo 0.04 0.65 := by
  refine Moment.truncated_moment E h window_guarantees.1
    (Finite.c_le_C.trans_lt restricted_stream.1) (remaining_rates E h) ?_
  exact Moment.variance_verified E h

end Sharp.PS
