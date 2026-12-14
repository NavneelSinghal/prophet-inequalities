module

public import ProphetSecretary.Games
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Classical Topology ENNReal BigOperators NNReal

namespace Sharp.Cloud

scoped instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform]

scoped instance normalize_prob (ν : Law) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (normalize ν) := by
  unfold normalize
  split_ifs with h
  · infer_instance
  · constructor
    simp [ENNReal.inv_mul_cancel h (measure_ne_top ν univ)]

scoped instance batch_prob (ν : Law) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (batchLaw ν) := by unfold batchLaw; infer_instance

abbrev Point := ℝ × ℝ
abbrev Tape := ℕ → Point
def tape (ρ : Measure Point) : Measure Tape := Measure.infinitePi fun _ => ρ

scoped instance tape_prob (ρ : Measure Point) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (tape ρ) := by unfold tape; infer_instance

variable (ρ : Measure Point) [IsProbabilityMeasure ρ]

/-- Replacing one coordinate by a fresh independent sample preserves the tape law. -/
theorem update_preserving (i : ℕ) :
    MeasurePreserving (fun z : Tape × Point => Function.update z.1 i z.2)
      ((tape ρ).prod ρ) (tape ρ) := by
  let f := fun z : Tape × Point => Function.update z.1 i z.2
  have hf : Measurable f := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst j; simpa [f] using (measurable_snd (α:=Tape) (β:=Point))
    · simp only [f, Function.update_of_ne h]
      fun_prop
  refine ⟨hf, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply hf (.pi s.countable_toSet fun j _ => ht j)]
  by_cases h : i ∈ s
  · have he : f ⁻¹' ((s : Set ℕ).pi t) =
        (((s.erase i : Finset ℕ) : Set ℕ).pi t) ×ˢ t i := by
      ext z
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_erase, mem_prod, f]
      constructor
      · intro hh
        constructor
        · rintro j ⟨hj,hjs⟩
          simpa [hj] using hh j hjs
        · simpa using hh i h
      · rintro ⟨hh,hz⟩ j hj
        by_cases hji : j = i
        · subst j; simpa using hz
        · simpa [hji] using hh j ⟨hji,hj⟩
    rw [he, Measure.prod_prod, tape, Measure.infinitePi_pi _ (fun j _ => ht j),
      Finset.prod_erase_mul _ _ h]
  · have he : f ⁻¹' ((s : Set ℕ).pi t) = ((s : Set ℕ).pi t) ×ˢ univ := by
      ext z
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true, f]
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact h hj)]
    rw [he, Measure.prod_prod, tape, Measure.infinitePi_pi _ (fun j _ => ht j), measure_univ, mul_one]

theorem swap_preserving (i j : ℕ) :
    MeasurePreserving (fun z : Tape => z ∘ Equiv.swap i j) (tape ρ) (tape ρ) := by
  let e := Equiv.swap i j
  have he : (fun z : Tape => z ∘ Equiv.swap i j) =
      (MeasurableEquiv.piCongrLeft (fun _ => Point) e : Tape ≃ᵐ Tape) := by
    funext z k
    obtain ⟨l,rfl⟩ := e.surjective k
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp [e]
  rw [he]
  exact ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ => ρ) e⟩


theorem tape_injective [NullSingletonClass ρ] :
    ∀ᵐ w ∂tape ρ, Function.Injective w := by
  suffices hh : ∀ i j : ℕ, ∀ᵐ w ∂tape ρ, w i = w j → i = j by
    have := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))
    filter_upwards [this] with w hw i j
    exact hw i j
  intro i j
  by_cases hij : i = j
  · exact .of_forall fun _ _ => hij
  have he : MeasurableSet {w : Tape | w i = w j} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  suffices hh : ∀ᵐ w ∂tape ρ, w i ≠ w j from hh.mono fun _ h h' => (h h').elim
  have hp := update_preserving ρ i
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable he.compl).mpr
  apply (Measure.ae_prod_iff_ae_ae (hp.measurable he.compl)).mpr
  filter_upwards with w
  simp [Function.update_of_ne (Ne.symm hij), ae_iff]

scoped instance point_null (ν : Law) [IsFiniteMeasure ν] :
    NullSingletonClass (uniform.prod ν) := by
  constructor
  intro p
  have he : ({p} : Set Point) = {p.1} ×ˢ {p.2} := by simp
  rw [he, Measure.prod_prod]
  simp [uniform]

theorem batch_injective (ν : Law) [IsFiniteMeasure ν] :
    ∀ᵐ b ∂batchLaw ν, Function.Injective b.2 :=
  measurePreserving_snd.quasiMeasurePreserving.ae
    (tape_injective (uniform.prod (normalize ν)))

theorem cloud_swap (n i : ℕ) (hi : i < n+1) (w : Tape) :
    cloud (n+1,w ∘ Equiv.swap i n) = cloud (n+1,w) := by
  have hh (k : ℕ) (hk : k < n+1) : Equiv.swap i n k < n+1 := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  ext p
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,hh k hk,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,hh k hk,by simp⟩

theorem cloud_update (n : ℕ) (w : Tape) (p : Point) :
    cloud (n+1,Function.update w n p) = insert p (cloud (n,w)) := by
  ext q
  constructor
  · rintro ⟨k,hk,rfl⟩
    change k < n+1 at hk
    by_cases h : k = n
    · subst k; exact Or.inl (Function.update_self _ _ _)
    · exact Or.inr ⟨k,show k < n by omega,(Function.update_of_ne h _ _).symm⟩
  · rintro (rfl | ⟨k,hk,rfl⟩)
    · exact ⟨n,show n < n+1 by omega,Function.update_self _ _ _⟩
    · change k < n at hk
      exact ⟨k,show k < n+1 by omega,Function.update_of_ne (ne_of_lt hk) _ _⟩


/-- Conditional exchangeability, preliminaries.tex:116–120. The n+1 possible
designated points contribute equally. Resampling the last point makes its
position independent of the first n points. -/
theorem conditional_sum (f : Set Point → Point → ℝ≥0∞)
    (hf : Measurable fun z : Batch × Point => f (cloud z.1) z.2) (n : ℕ) :
    (∫⁻ w, ∑ i ∈ Finset.range (n+1), f (cloud (n+1,w)) (w i) ∂tape ρ) =
    ((n:ℝ≥0∞)+1) * ∫⁻ w, ∫⁻ p, f (insert p (cloud (n,w))) p ∂ρ ∂tape ρ := by
  let g := fun i (w : Tape) => f (cloud (n+1,w)) (w i)
  have hg (i : ℕ) : Measurable (g i) :=
    hf.comp ((measurable_const.prodMk measurable_id).prodMk (measurable_pi_apply i))
  have hs (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (∫⁻ w, g i w ∂tape ρ) = ∫⁻ w, g n w ∂tape ρ := by
    rw [← (swap_preserving ρ i n).lintegral_comp (hg i)]
    simp only [g, cloud_swap _ _ (Finset.mem_range.mp hi), Function.comp_apply,
      Equiv.swap_apply_left]
  rw [lintegral_finsetSum (f:=g) _ (fun i _ => hg i), Finset.sum_congr rfl hs,
    Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_succ]
  congr 1
  have hp := update_preserving ρ n
  rw [← hp.lintegral_comp (hg n), lintegral_prod (fun z : Tape × Point => g n (Function.update z.1 n z.2)) ((hg n).comp hp.measurable).aemeasurable]
  simp only [g, cloud_update, Function.update_self]

theorem poisson_shift (r : ℝ≥0) (n : ℕ) :
    ((n:ℝ≥0∞)+1) * poissonMeasure r {n+1} = r * poissonMeasure r {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  have he : (n:ℝ≥0∞) + 1 = ENNReal.ofReal ((n:ℝ)+1) := by rw [ENNReal.ofReal_add (by positivity) (by positivity)]; simp
  rw [he, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem point_factor (ν : Law) [IsFiniteMeasure ν] :
    uniform.prod ν = (ν univ) • (uniform.prod (normalize ν)) := by
  apply Measure.prod_eq
  intro s t _ _
  rw [smul_apply, Measure.prod_prod, smul_eq_mul, mul_left_comm]
  unfold normalize
  split_ifs with h
  · have hz := measure_mono (μ:=ν) (subset_univ t)
    rw [h] at hz
    simp [h, nonpos_iff_eq_zero.mp hz]
  · simp only [smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h (measure_ne_top ν univ), one_mul]


theorem measurable_sum (f : Set Point → Point → ℝ≥0∞)
    (hf : Measurable fun z : Batch × Point => f (cloud z.1) z.2) :
    Measurable (fun b : Batch => ∑ i ∈ Finset.range b.1, f (cloud b) (b.2 i)) := by
  apply measurable_from_prod_countable_right
  intro n
  exact Finset.measurable_fun_sum (Finset.range n) (f:=fun i w => f (cloud (n,w)) (w i)) fun i _ =>
    hf.comp ((measurable_const.prodMk measurable_id).prodMk (measurable_pi_apply i))

/-- The nonnegative Mecke identity for the finite Poisson sampler. The two
measurability hypotheses only use the sampler, so the set of configurations
does not require a separate measurable space. See preliminaries.tex:115–127. -/
theorem mecke (ν : Law) [IsFiniteMeasure ν] (f : Set Point → Point → ℝ≥0∞)
    (hf : Measurable fun z : Batch × Point => f (cloud z.1) z.2)
    (hi : Measurable fun z : Batch × Point => f (insert z.2 (cloud z.1)) z.2) :
    (∫⁻ b, ∑ i ∈ Finset.range b.1, f (cloud b) (b.2 i) ∂batchLaw ν) =
    ∫⁻ p, ∫⁻ b, f (insert p (cloud b)) p ∂batchLaw ν ∂uniform.prod ν := by
  let r := (ν univ).toNNReal
  let ρ := uniform.prod (normalize ν)
  let g := fun b : Batch => ∫⁻ p, f (insert p (cloud b)) p ∂ρ
  have hg : Measurable g := Measurable.lintegral_prod_right
    (f:=fun b p => f (insert p (cloud b)) p) hi
  rw [point_factor, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_lintegral_swap (f:=fun b p => f (insert p (cloud b)) p) hi.aemeasurable]
  change (∫⁻ b, ∑ i ∈ Finset.range b.1, f (cloud b) (b.2 i)
    ∂(poissonMeasure r).prod (tape ρ)) =
    ν univ * ∫⁻ b, g b ∂(poissonMeasure r).prod (tape ρ)
  rw [lintegral_prod _ (measurable_sum f hf).aemeasurable,
    lintegral_prod _ hg.aemeasurable, lintegral_countable', lintegral_countable',
    tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  simp only [Finset.range_zero, Finset.sum_empty, lintegral_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  rw [conditional_sum ρ f hf n]
  have hs := poisson_shift r n
  have hr : (r:ℝ≥0∞) = ν univ := ENNReal.coe_toNNReal (measure_ne_top ν univ)
  rw [hr] at hs
  unfold g
  rw [mul_comm ((n:ℝ≥0∞)+1), mul_assoc, hs]
  ac_rfl

end Sharp.Cloud

