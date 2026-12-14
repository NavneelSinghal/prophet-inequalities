module

public import ProphetSecretary.Proofs.Prices.ApproxClocks
public import ProphetSecretary.Proofs.Prices.ApproxMaximum
public import ProphetSecretary.Proofs.Prices.ApproxSlots
public import ProphetSecretary.Proofs.Prices.ApproxTailFail
public import ProphetSecretary.Proofs.Prices.ApproxXi
import Mathlib.Tactic.Linarith

/-! The price approximation in ran.tex. The coupling uses the same clocks
at every remaining time. Its error has a deterministic tail bound and
a term controlled by the fluctuation in the number of pending slots. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

variable {E : Normal} {n : ℕ}

variable {s : ℝ} {μ : Measure (Sample × Sample)}

private def tailError (E : Normal) (n : ℕ) :=
  Cut.error E.ordinary n +
    (1 - ((tail E n).sample.map (tail E n).M).real {0}) * (E.G.V+1)

private def bound (E : Normal) (s : ℝ) (n : ℕ) :=
  (Slots.error (E.G.V+s) E.γ n + (E.G.V+s+1)*E.γ / √n) + tailError E n

private theorem bound_limit (h : E.valid) (s : ℝ) : Tendsto (bound E s) atTop (𝓝 0) := by
  have ht := (Cut.error_limit (ordinary_bound h)).add
    (((tail_none_limit h).const_sub 1).mul_const (E.G.V+1))
  have hs := (Slots.error_tendsto (E.G.V+s) E.γ).add
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop ((E.G.V+s+1)*E.γ))
  simpa only [sub_self,zero_mul,zero_add] using! hs.add ht

private theorem estimate (h : E.valid) (hn : 1 ≤ n) (hs : s ∈ Ioc 0 1)
    (hp : MeasurePreserving (slotTimes n) μ (Slots.clocksLaw n))
    (he : ∀ᵐ z ∂μ, ∀ k : ℕ, (z.1.1 (n+k)).1 = (z.2.1 k).1) :
    pathError (approx E n) E.ordinary s μ ≤ bound E s n := by
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mp
      (by rw [hp.map_eq]; infer_instance)
  have hc := Ioc_subset_Icc_self hs
  have hI : Integrable (discrepancy E s n) (Slots.clocksLaw n) :=
    (integrable_const _).add ((Slots.clockCount_fraction_integrable n s).const_mul _)
  have hi := hp.integrable_comp_of_integrable hI
  refine (integral_mono_of_nonneg
    (.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (hi.add (integrable_const (tailError E n))) ?_).trans ?_
  · filter_upwards [he] with z hz
    have hu := add_le_add
      (abs_sub_le (Prices.price (approx E n) s z.1) (Prices.price (stage E n) s z.2)
        (Prices.price E.ordinary s z.2))
      (abs_sub_le (probLeft (approx E n) s z.1) (probLeft (stage E n) s z.2)
        (probLeft E.ordinary s z.2))
    have hf : |probLeft (stage E n) s z.2 - probLeft E.ordinary s z.2| ≤
        1 - ((tail E n).sample.map (tail E n).M).real {0} := fail_tail h n hc z.2
    refine hu.trans ?_
    rw [add_add_add_comm]
    refine add_le_add (slot_le h hn hs z hz) ?_
    unfold tailError
    rw [mul_add,mul_one,← add_assoc]
    exact add_le_add (price_tail h n hs z.2) hf
  · have heq : (∫ z, (discrepancy E s n ∘ slotTimes n) z ∂μ) =
        ∫ t, discrepancy E s n t ∂Slots.clocksLaw n := by
      rw [← hp.map_eq] at hI ⊢
      exact (integral_map hp.measurable.aemeasurable hI.aestronglyMeasurable).symm
    simp only [Pi.add_apply]
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,heq,bound]
    refine add_le_add ?_ le_rfl
    unfold discrepancy
    rw [integral_add (integrable_const _) ((Slots.clockCount_fraction_integrable n s).const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul]
    have hn' := mul_nonneg (add_nonneg (add_nonneg (ordinary_bound h).1 hs.1.le) zero_le_one)
      (show 0 ≤ E.γ from measureReal_nonneg)
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (Slots.clockCount_fraction n hn hc)
      hn').trans_eq (by rw [mul_one_div]))

theorem paths (h : E.valid) :
    ∃ μ : ℕ → Measure (Sample × Sample),
      (∀ n ≥ 1, coupling (approx E n) E.ordinary (μ n)) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, Tendsto (fun n => pathError (approx E n) E.ordinary s (μ n))
        atTop (𝓝 0) := by
  have hc (n : ℕ) : ∃ μ : Measure (Sample × Sample), 1 ≤ n →
      coupling (approx E n) E.ordinary μ ∧ MeasurePreserving (slotTimes n) μ (Slots.clocksLaw n) ∧
      ∀ᵐ z ∂μ, ∀ k : ℕ, (z.1.1 (n+k)).1 = (z.2.1 k).1 := by
    by_cases hn : 1 ≤ n
    · obtain ⟨μ,hμ⟩ := clocks h n hn
      exact ⟨μ,fun _ => hμ⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose μ hμ using hc
  refine ⟨μ,fun n hn => (hμ n hn).1,fun s hs => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (bound_limit h s)
    (.of_forall fun _ => integral_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  exact (eventually_ge_atTop 1).mono fun n hn =>
    estimate h hn hs (hμ n hn).2.1 (hμ n hn).2.2

end Sharp.Prices.Approx

namespace Sharp.Prices

/-- ps/ran.tex:350 · lemma ran:slots -/
theorem price_approximation_verified (E : Normal) (h : E.valid) (_hb : E.d < top E) :
    (∀ n ≥ 1, (approx E n).sample.map (approx E n).M = E.ordinary.sample.map E.O) ∧
    (∃ μ : ℕ → Measure (Sample × Sample),
      (∀ n ≥ 1, coupling (approx E n) E.ordinary (μ n)) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, Tendsto (fun n => pathError (approx E n) E.ordinary s (μ n)) atTop (𝓝 0)) ∧
    ∀ f : ℝ → ℝ, Continuous f → (∃ K, ∀ x, |f x| ≤ K) →
      Tendsto (fun n => xi (approx E n) E.q f) atTop (𝓝 (xi E.ordinary E.q f)) := by
  obtain ⟨μ,hc,ht⟩ := Approx.paths h
  exact ⟨Approx.maximum_eq h,⟨μ,hc,ht⟩,Approx.xi_limit h (Approx.maximum_eq h) μ hc ht⟩

end Sharp.Prices
