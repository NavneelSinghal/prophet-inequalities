module

public import ProphetSecretary.Proofs.Games.SlotsRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Game

/-- The change of variable u = sin² z in ps/limits.tex. Both endpoints
are excluded when cancelling the cosine in the transformed integrand. -/
theorem integral_sqrt_odds :
    (∫ u in (0:ℝ)..1, √(u/(1-u))) = π/2 := by
  let f (z : ℝ) := sin z ^ 2
  let g (u : ℝ) := √(u/(1-u))
  let d (z : ℝ) := 2 * sin z * cos z
  have hd (z : ℝ) : HasDerivAt f (d z) z := by
    have hh := (hasDerivAt_sin z).pow 2
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hh
    exact hh
  have hs (z : ℝ) (hz : z ∈ Ioo (0:ℝ) (π/2)) : 0 < sin z :=
    sin_pos_of_pos_of_lt_pi hz.1 (hz.2.trans (by linarith [pi_pos]))
  have hc (z : ℝ) (hz : z ∈ Ioo (0:ℝ) (π/2)) : 0 < cos z :=
    cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos pi_div_two_pos).trans hz.1,hz.2⟩
  have hp (z : ℝ) (hz : z ∈ Ioo (min 0 (π/2)) (max 0 (π/2))) : 0 ≤ d z := by
    rw [min_eq_left pi_div_two_pos.le,max_eq_right pi_div_two_pos.le] at hz
    exact mul_nonneg (mul_nonneg (by norm_num) (hs z hz).le) (hc z hz).le
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g:=g) (a:=0) (b:=π/2) (f:=f) (f':=d)
    ((continuous_sin.pow 2).continuousOn) (fun z _ => hd z) hp
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f (π/2) = 1 := by simp [f]
  rw [h0,h1] at he
  rw [← he]
  calc
    _ = ∫ z in (0:ℝ)..π/2, 2 * sin z ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le pi_div_two_pos.le
      intro z hz
      have hcos := hc z hz
      simp only [Function.comp_apply,f,g,d,← cos_sq' z, sqrt_div (sq_nonneg _),
        sqrt_sq (hs z hz).le, sqrt_sq hcos.le]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_sin_sq]
      simp
      ring

def extraRate (N : ℕ) (β θ u : ℝ) (t : Fin N → ℝ) :=
  max (β * (clockCount N (1-u) t : ℝ) / (1-u) - N * θ) 0

def extraMean (N : ℕ) (β θ u : ℝ) :=
  ∫ t, extraRate N β θ u t ∂clocksLaw N

theorem extra_le (N : ℕ) {β θ u : ℝ} (hβ : 0 ≤ β) (hb : β ≤ θ)
    (hu : u ∈ Ioo (0:ℝ) 1) (t : Fin N → ℝ) :
    extraRate N β θ u t ≤ β / (1-u) * |(clockCount N (1-u) t : ℝ) - N*(1-u)| := by
  have hs := sub_pos.mpr hu.2
  have hpos : 0 ≤ β / (1-u) := div_nonneg hβ hs.le
  unfold extraRate
  apply max_le _ (mul_nonneg hpos (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hpos)
  rw [mul_sub,show β / (1-u) * ((N:ℝ)*(1-u)) = N*β by field_simp,
    div_mul_eq_mul_div]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hb (by positivity)) _

theorem extraMean_le (N : ℕ) {β θ u : ℝ} (hβ : 0 ≤ β) (hb : β ≤ θ)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    extraMean N β θ u ≤ β * √N * √(u/(1-u)) := by
  have hs := sub_pos.mpr hu.2
  have hI : 1-u ∈ Icc (0:ℝ) 1 := ⟨hs.le,sub_le_self _ hu.1.le⟩
  have hi : Integrable (fun t => |(clockCount N (1-u) t : ℝ) - N * (1-u)|) (clocksLaw N) :=
    (((clockCount_memLp N (1-u)).integrable (by norm_num)).sub (integrable_const _)).abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (hi.const_mul (β/(1-u))) (.of_forall (extra_le N hβ hb hu))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (clockCount_deviation N hI) (div_nonneg hβ hs.le)).trans_eq ?_
  rw [sub_sub_cancel,sqrt_mul (by positivity),sqrt_mul hs.le,sqrt_div hu.1.le]
  have hp := sqrt_pos_of_pos hs
  field_simp
  rw [sq_sqrt hs.le]
  ring

/-- Integrating the additional arrival rate costs at most πβ√N/2.
The expectation is unconditional, as in ps/limits.tex. -/
theorem extra_integral_le (N : ℕ) {β θ : ℝ} (hβ : 0 ≤ β) (hb : β ≤ θ) :
    (∫ u in (0:ℝ)..1, extraMean N β θ u) ≤ π * β * √N / 2 := by
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (integral_sqrt_odds.trans_ne pi_div_two_pos.ne')
  have hu := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  have hI : ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 1), u ∈ Ioo (0:ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _)
    (Integrable.const_mul hu (β*√N)) (hI.mono fun _ hx => extraMean_le N hβ hb hx)).trans_eq ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_sqrt_odds]
  ring

/-- Two applications of the Poisson shift show that the expected number
of ordered pairs is the square of the rate. Each collision contributes
at least two ordered pairs. -/
theorem poisson_collision (r : ℝ≥0) :
    (poissonMeasure r).real (Ici 2) ≤ (r:ℝ)^2/2 := by
  let μ := poissonMeasure r
  have he : (∑' n, μ {n}) = 1 := by
    simpa [lintegral_countable'] using (show (∫⁻ _n, (1:ℝ≥0∞) ∂μ) = 1 by simp)
  have he' : (Ici (2:ℕ)) = ⋃ n : ℕ, {n+2} := by
    ext n
    simp only [mem_Ici,mem_iUnion,mem_singleton_iff]
    exact ⟨fun h => ⟨n-2, by omega⟩,fun ⟨k,h⟩ => by omega⟩
  have hpair (n : ℕ) : 2 * μ {n+2} ≤ (r:ℝ≥0∞)^2 * μ {n} := by
    have hk : (2:ℝ≥0∞) ≤ (n+1:ℝ≥0∞) * ((↑(n+1):ℝ≥0∞)+1) := by
      have h1 : (1:ℝ≥0∞) ≤ (n+1:ℝ≥0∞) := by simp
      have h2 : (2:ℝ≥0∞) ≤ (↑(n+1):ℝ≥0∞)+1 := by
        simpa [one_add_one_eq_two] using add_le_add h1 (le_refl (1:ℝ≥0∞))
      simpa using mul_le_mul' h1 h2
    refine (mul_le_mul_left hk _).trans_eq ?_
    unfold μ
    rw [mul_assoc,Cloud.poisson_shift r (n+1),mul_left_comm,Cloud.poisson_shift r n,
      ← mul_assoc,← sq]
  have h : 2 * μ (Ici 2) ≤ (r:ℝ≥0∞)^2 := by
    rw [he']
    refine (mul_le_mul_right (measure_iUnion_le _) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    exact (tsum_le_tsum hpair).trans_eq (by rw [ENNReal.tsum_mul_left, he, mul_one])
  have ht := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow, ENNReal.coe_toReal] at ht
  change (μ (Ici 2)).toReal ≤ _
  linarith

theorem any_collision (N : ℕ) (r : ℝ≥0) :
    (Measure.pi (fun _ : Fin N => poissonMeasure r)).real
      {t | ∃ i, 2 ≤ t i} ≤ N * (r:ℝ)^2/2 := by
  let μ := Measure.pi (fun _ : Fin N => poissonMeasure r)
  have he : {t : Fin N → ℕ | ∃ i, 2 ≤ t i} =
      ⋃ i, Function.eval i ⁻¹' (Ici (2:ℕ)) := by ext t; simp
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hi (i : Fin N) : μ.real (Function.eval i ⁻¹' (Ici (2:ℕ))) ≤ (r:ℝ)^2/2 := by
    have hp := measurePreserving_eval (fun _ : Fin N => poissonMeasure r) i
    rw [measureReal_def,hp.measure_preimage measurableSet_Ici.nullMeasurableSet]
    exact poisson_collision r
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  simp [mul_div_assoc]

/-- At the end of the two simulations both contributions have the scale
in the statement of Lemma lem:slots in ps/limits.tex. -/
theorem total_error_le {m N : ℕ} (hm : 1 ≤ m) (hN : N ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) :
    let θ := γ/m
    let β := 1 - exp (-θ)
    (∫ u in (0:ℝ)..1, extraMean N β θ u) + N * θ^2/2 ≤
      π*γ/(2*√m) + γ^2/(2*m) := by
  let θ := γ/(m:ℝ)
  let β := 1 - exp (-θ)
  have hm' : (0:ℝ) < m := by positivity
  have hθ : 0 ≤ θ := div_nonneg hγ hm'.le
  have hβ : 0 ≤ β := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hθ))
  have hb : β ≤ θ := by unfold β; linarith [add_one_le_exp (-θ)]
  have hn : (N:ℝ) ≤ m := by exact_mod_cast hN
  apply add_le_add
  · refine (extra_integral_le N hβ hb).trans ?_
    calc
      _ ≤ π * θ * √m / 2 := by gcongr
      _ = _ := by
        unfold θ
        have hsq := sqrt_pos_of_pos hm'
        field_simp
        rw [sq_sqrt hm'.le]
  · calc
      _ ≤ m * θ^2/2 := by gcongr
      _ = _ := by unfold θ; field_simp

end Sharp.PS.Slots
