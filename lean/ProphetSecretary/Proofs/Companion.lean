module

public import ProphetSecretary.Companion
public import ProphetSecretary.Proofs.IID.Bellman
public import ProphetSecretary.Proofs.IID.CellComparison
public import ProphetSecretary.Proofs.IID.FinitePoisson
public import ProphetSecretary.Proofs.Finite
import ProphetSecretary.Proofs.IID.Prizes
import ProphetSecretary.Proofs.IID.Ranks
import ProphetSecretary.Proofs.IID.Reduction
import ProphetSecretary.Proofs.IID.PoissonReduction
import ProphetSecretary.Proofs.IID.Equivalent
import ProphetSecretary.Proofs.IID.LPAlgebraic
import ProphetSecretary.Proofs.IID.LPRational
import ProphetSecretary.Proofs.IID.Insertion
import ProphetSecretary.Proofs.IID.Criterion
import ProphetSecretary.Proofs.IID.UpperLimit
import ProphetSecretary.Proofs.IID.Checks.All
import ProphetSecretary.Proofs.IID.CellChecks.All
import ProphetSecretary.Proofs.IID.SharedChecks.All
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID

/-- iid/preliminaries.tex:14 · proposition prop:one -/
theorem one : cn 1 = 3/4 := le_antisymm Finite.upper_one Finite.lower_one

/-- iid/preliminaries.tex:53 · lemma lem:reduce -/
theorem reduction :
    (∀ (n : ℕ), 1 ≤ n → ∀ d ≥ 0, ∀ μ, Offer μ →
      let X := anchored n d μ
      let Y := anchored n d (reduce d μ)
      prophet Y = prophet X ∧ secretary Y ≤ secretary X) ∧
    (∀ d ν, poissonInput d ν →
      let G := restricted d ν
      let F := restricted d (ν.restrict (Ioi d))
      F.P = G.P ∧ F.V ≤ G.V) ∧
    (∀ n ≥ 1, cn n = reducedFinite n) ∧ CP = infRates univ := by
  exact ⟨fun n _ _ hd _ hμ => Finite.reduce_finite n hd hμ,
    fun _ _ h => ⟨reduce_P h, reduce_V h⟩, Finite.reduce_inf, reduce_inf_poisson⟩

/-- iid/preliminaries.tex:106 · lemma lem:insert -/
theorem insertion (I : Ranked) (r : Policy) (hr : I.legal r)
    (td : Option ℝ) (ht : ∀ t, td = some t → t ∈ Icc (0:ℝ) 1)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (ha : A ⊆ Icc 0 1 ×ˢ Icc 0 I.rate) :
    prob (I.draws td) (fun z => Ranked.inside A (I.chosen r z)) =
      (∫ p in A, I.acceptProb r td p) ∧
    (∫ z, if Ranked.inside A (I.chosen r z) then I.x (amount (I.chosen r z)) else 0 ∂I.draws td) =
      ∫ p in A, I.x p.2 * I.acceptProb r td p :=
  ⟨Ranked.insertion_prob hr hA ha td, Ranked.insertion_reward hr hA ha td⟩

/-- iid/preliminaries.tex:148 · lemma lem:poissonbellman -/
theorem poisson_bellman (I : Ranked) :
    I.equations I.V I.W ∧
    (∀ v w, I.equations v w → EqOn v I.V (Icc 0 1) ∧ EqOn w I.W (Icc 0 1)) ∧
    (∀ s ∈ Ioc (0:ℝ) 1, HasDerivWithinAt I.W
      (s * (∫ z, pos (I.x z-I.U s) ∂I.ranks) + max I.d (I.V s)) (Icc 0 1) s) ∧
    Tendsto I.U (𝓝[>] 0) (𝓝 I.d) ∧ I.game.V = I.U 1 ∧
    I.game.Legal I.threshold ∧ I.game.value I.threshold = I.game.V ∧
    (∀ v w, v ∈ Ioo 0 I.rate → w ∈ Ioo 0 I.rate → v ≤ w →
      ∀ z, z ≤ I.x w → z ≤ I.x v) := by
  exact bellman_verified I

/-- iid/finite-poisson-comparison.tex:7 · proposition prop:finite -/
theorem finite_to_poisson (n : ℕ) (hn : 2 ≤ n) : CP ≤ cn n := by
  exact finite_to_poisson_verified n hn

/-- iid/finite-poisson-comparison.tex:95 · proposition prop:reverse -/
theorem poisson_to_finite (I : Ranked) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)/(n+1) * f (I.rate/(n+1))^2 * cn n ≤ I.ratio := by
  exact poisson_to_finite_verified poisson_bellman I n hn

/-- iid/finite-poisson-comparison.tex:132 · corollary cor:equal -/
theorem equivalent : Tendsto cn atTop (𝓝 CP) ∧ C = CP :=
  Finite.equivalent_of_comparisons reduction.2.2.2 finite_to_poisson poisson_to_finite

/-- iid/upper-bound.tex:2 · proposition prop:upper -/
theorem upper_bound : CP < upper ∧ C < upper := by
  obtain ⟨v,w,hl⟩ := Upper.limiting_exists Upper.stream
  have hc := Upper.cp_lt_of_limit Upper.reward_bound hl
    (by rw [Upper.stream_prophet]; exact (Upper.Barrier.upper_online hl).trans_lt Upper.strict_gap)
    (fun K => ⟨(poisson_bellman K).1,(poisson_bellman K).2.2.2.2.1⟩)
  exact ⟨hc, equivalent.2.trans_lt hc⟩

/-- iid/lower-bound.tex:8 · lemma lem:rank -/
theorem rank_criterion (I : Ranked) (r : Policy) (hr : I.legal r) (g : ℝ) (hg : g ∈ Icc 0 1)
    (h : (g ≤ 1 - I.miss r ∧ ∀ v ∈ Icc 0 I.rate, g*(1-exp (-v)) ≤ I.L r v) ∨
      (g*exp (-I.rate) ≤ I.β r ∧ ∀ᵐ v ∂I.ranks, g*exp (-v) ≤ I.ℓ r v)) :
    g*I.game.P ≤ I.earn r := by
  rcases h with ⟨hb,hc⟩ | ⟨hb,hc⟩
  · exact Ranked.criterion_cumulative hr hb hc
  · exact Ranked.criterion_density hr hb hc

/-- iid/lower-bound.tex:29 · lemma lem:mass -/
theorem mass (I : Ranked) (r : Policy) (hr : I.legal r) (g : ℝ) (hg : g ∈ Ioo 0 1)
    (l : ℝ → ℝ) (hl : ContinuousOn l (Icc 0 I.rate)) (he : l =ᵐ[I.ranks] I.ℓ r)
    (hb : I.β r = g*exp (-I.rate))
    (hm : ∀ v ∈ Icc 0 I.rate, l 0-l v = g*(1-exp (-v))) :
    I.earn r = g*I.game.P + (1-g-I.miss r)/I.rate * (∫ v, I.x v ∂I.ranks) ∧
    (I.miss r ≤ 1-g → g*I.game.P ≤ I.earn r) :=
  Ranked.mass_formula hr l he hb hm

private theorem middle_inputs :
    Middle.Bounds Middle.canonical ∧
    ∀ l ∈ Set.Icc (0.30 : ℝ) 0.55, Middle.Implements l (Middle.canonical l) :=
  Middle.Checks.verified

/-- iid/lower-bound.tex:75 · proposition prop:all-rates -/
theorem all_rates (I : Ranked) : lower ≤ I.ratio ∧
    (I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate → 0.722635390 ≤ I.ratio) := by
  obtain ⟨hb,hs⟩ := middle_inputs
  exact Middle.all_rates hb hs Common.FP.exterior_verified I

/-- iid/lower-bound.tex:343 · proposition prop:localize -/
theorem localize : infRates univ = infRates {l | |l-anchorRate| < 1/10^13} ∧
    infRates univ = infRates (Iic 0.410) := by
  obtain ⟨hb,hs⟩ := middle_inputs
  exact Middle.localize hb hs Common.FP.exterior_verified reduction.2.2.2 upper_bound.1

private theorem factor_lower {x : ℝ} (hx : 0 < x) : 1-x ≤ f x ^ 2 := by
  have he : 1 + x + x^2/2 ≤ exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx.le 3
  have hn : exp (-x) ≤ 1 - x + x^2/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
    have hp : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
    nlinarith only [mul_le_mul_of_nonneg_right he hp,sq_nonneg (x^2)]
  have hf : 1-x/2 ≤ f x := by
    rw [f,ite_eq_right hx.ne', le_div_iff₀ hx]
    linarith
  linarith only [hf,sq_nonneg (f x - 1)]

/-- iid/finite-horizons.tex:7 · corollary cor:horizon -/
theorem horizon (n : ℕ) (hn : 2 ≤ n) :
    cn n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1)) := by
  have hn' : 1 ≤ n := by omega
  refine ⟨sub_nonneg.mpr (equivalent.2.trans_le (finite_to_poisson n hn)), ?_⟩
  rw [sub_le_comm, equivalent.2, reduction.2.2.2, localize.2, infRates]
  let J : Ranked := ⟨0, 0.4, fun _ => 1, le_rfl, by norm_num, measurable_const,
    fun _ _ _ _ _ => le_rfl, ae_of_all _ (fun _ => zero_lt_one),
    integrableOn_const (by simp [Real.volume_Ioo])⟩
  refine le_csInf ⟨J.ratio,J,show (0.4:ℝ) ≤ 0.410 by norm_num,rfl⟩ ?_
  rintro _ ⟨I,hI,rfl⟩
  change I.rate ≤ 0.410 at hI
  have hp : 0 < (n:ℝ)+1 := by positivity
  have he : 1-0.410/((n:ℝ)+1) ≤ f (I.rate/((n:ℝ)+1))^2 :=
    (sub_le_sub_left (div_le_div_of_nonneg_right hI hp.le) 1).trans
      (factor_lower (div_pos I.hr hp))
  refine le_trans ?_ (poisson_to_finite I n hn')
  calc
    _ ≤ (1-1.41/((n:ℝ)+1))*cn n := by
      linarith only [mul_le_mul_of_nonneg_left (Finite.cn_le_one n hn')
        (show 0 ≤ 1.41/((n:ℝ)+1) by positivity)]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_
        (mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)/(n+1) by positivity))) (Finite.cn_nonneg n)
      field_simp
      linarith

/-- iid/finite-horizons.tex:53 · proposition prop:lp -/
theorem finite_dimensional (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Ω n K ≤ (cn n)⁻¹ ∧ (cn n)⁻¹ ≤ Ω n K + (n:ℝ)/K ∧ IsAlgebraic ℚ (cn n) := by
  exact Finite.finite_dimensional n K hn hK

/-- iid/finite-horizons.tex:103 · proposition prop:two -/
theorem two : cn 2 = 3/4 := le_antisymm Finite.upper_two Finite.lower_two

/-- iid/finite-horizons.tex:149 · proposition prop:three -/
theorem three : cn 3 ≤ 1714857508/2289148885 ∧ (1714857508:ℝ)/2289148885 < 3/4 :=
  ⟨Finite.upper_three, by norm_num⟩

/-- iid/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:71 · theorem thm:main -/
theorem sharp_ratio :
    lower ≤ C ∧ C < upper ∧ |C - rounded| < 1 / (2 * 10^28) ∧
    Tendsto cn atTop (𝓝 C) ∧ C = CP := by
  have hl : lower ≤ C := by
    obtain ⟨I⟩ := Ranked.exists_ranked
    rw [equivalent.2, reduction.2.2.2, infRates]
    refine le_csInf ⟨I.ratio,I,mem_univ _,rfl⟩ ?_
    rintro _ ⟨J,_,rfl⟩
    exact (all_rates J).1
  refine ⟨hl,upper_bound.2,?_,equivalent.2.symm ▸ equivalent.1,equivalent.2⟩
  have hu := upper_bound.2
  rw [abs_lt]
  unfold lower at hl
  unfold upper at hu
  unfold rounded
  constructor <;> linarith only [hl,hu]

/-- iid/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:80 · theorem thm:finite -/
theorem finite_horizons :
    cn 1 = 3/4 ∧ cn 2 = 3/4 ∧ (∀ n ≥ 1, IsAlgebraic ℚ (cn n)) ∧
    (∀ (n : ℕ), 2 ≤ n → cn n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1))) ∧
    ∀ (n : ℕ), 2 ≤ n → rational (RN n) ∧ RN n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1) + 1/(n:ℝ)) :=
  ⟨one, two, Finite.cn_algebraic, horizon, fun n hn => Finite.rn_horizon n hn (horizon n hn)⟩

end Sharp.IID
