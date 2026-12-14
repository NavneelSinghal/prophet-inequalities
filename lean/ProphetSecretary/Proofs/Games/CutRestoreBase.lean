module

public import ProphetSecretary.Proofs.Games.Truncate

/-! Private randomness used to restore the labels and bands of the
original game from a truncated sample, ps/at.tex lines 220–239. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Cut
open Game

variable {G : Game} {B : ℝ}

set_option linter.unusedVariables false in
/-- The cutoff determines the distribution of the replacement, while
the decision to use it depends only on the rounded mark. -/
def unround (m : ℕ) (x v : ℝ) := if x = 0 then v else x

def restore (m : ℕ) (p : Sample × Sample) : Sample :=
  (fun i => if i < m then ((p.1.1 i).1, unround m (p.1.1 i).2 (p.2.1 i).2) else p.2.1 i,
   fun k => if 0 < k ∧ k ≤ m+1 then p.1.2 k else p.2.2 k)

theorem unround_meas (m : ℕ) : Measurable (fun p : ℝ × ℝ => unround m p.1 p.2) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd measurable_fst

theorem restore_meas (m : ℕ) : Measurable (restore m) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun k => ?_)
  · by_cases hi : i < m
    · simp only [hi,ite_true]
      refine Measurable.prodMk (by fun_prop) ?_
      exact (unround_meas m).comp
        ((((measurable_pi_apply i).comp measurable_fst.fst).snd).prodMk
          ((measurable_pi_apply i).comp measurable_snd.fst).snd)
    · simp only [hi,ite_false]
      fun_prop
  · split_ifs <;> fun_prop

def labelLaw (G : Game) (i : ℕ) := if i ∈ G.active then G.law i else Measure.dirac 0

theorem labelLaw_prob (h : G.bounded B) (i : ℕ) : IsProbabilityMeasure (labelLaw G i) := by
  unfold labelLaw
  split_ifs with hi
  · exact (h.2.2.1 i hi).1.1
  · infer_instance

def smallLaw (μ : Law) (m : ℕ) := normalize (μ.restrict (Iic (cutoff m)))

theorem smallLaw_prob (μ : Law) [IsFiniteMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (smallLaw μ m) := by unfold smallLaw; infer_instance

def noiseClock (G : Game) (m i : ℕ) :=
  if i < m then uniform.prod (smallLaw (labelLaw G i) m) else G.clocks i

theorem noiseClock_prob (h : G.bounded B) (m i : ℕ) : IsProbabilityMeasure (noiseClock G m i) := by
  unfold noiseClock
  split
  · have := labelLaw_prob h i
    have := smallLaw_prob (labelLaw G i) m
    infer_instance
  · exact clocks_prob h i

def noise (G : Game) (m : ℕ) : Measure Sample :=
  (Measure.infinitePi (noiseClock G m)).prod (Measure.infinitePi G.batches)

theorem noise_prob (h : G.bounded B) (m : ℕ) : IsProbabilityMeasure (noise G m) := by
  have := noiseClock_prob h m
  have := batches_prob h
  unfold noise
  infer_instance

theorem noise_small (h : G.bounded B) (m : ℕ) :
    ∀ᵐ w ∂noise G m, ∀ i < m, (w.1 i).2 ≤ cutoff m := by
  have := noiseClock_prob h m
  have := batches_prob h
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
  have mp := (measurePreserving_eval_infinitePi (noiseClock G m) i).comp
    (measurePreserving_fst (ν := Measure.infinitePi G.batches))
  rw [noiseClock,ite_eq_left hi] at mp
  have := labelLaw_prob h i
  have := smallLaw_prob (labelLaw G i) m
  exact (measurePreserving_snd.comp mp).quasiMeasurePreserving.ae
    (p := fun y => y ≤ cutoff m)
    (normalized_ae (ae_restrict_mem measurableSet_Iic) (cutoff_pos m).le)

end Sharp.PS.Cut
