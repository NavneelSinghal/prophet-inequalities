module

public import ProphetSecretary.Proofs.Games.TrialSurvival
public import ProphetSecretary.Proofs.Games.TrialDerivative
import Mathlib.MeasureTheory.Integral.Layercake

/-! For a fixed trial time, the continuation gain is determined by the
pending set. Apply conditional survival to its positive level sets, then
integrate over the levels. The pending clocks have the same joint law in
the two games, even though their marks and streams differ. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Restore
open Game
variable {R F : Game} {B D t : ℝ} {j : ℕ}

def times (w : Sample) (i : ℕ) := (w.1 i).1

lemma times_map (h : R.bounded B) :
    MeasurePreserving times R.sample (Measure.infinitePi (fun _ : ℕ => uniform)) := by
  have := clocks_prob h
  have := batches_prob h
  have hc : MeasurePreserving (fun w : ℕ → ℝ × ℝ => fun i => (w i).1)
      (Measure.infinitePi R.clocks) (Measure.infinitePi (fun _ : ℕ => uniform)) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.infinitePi_map_pi _ (f := fun _ => Prod.fst) (fun _ => measurable_fst)]
    exact congrArg Measure.infinitePi (funext fun i => (clock_fst h i).map_eq)
  exact hc.comp (measurePreserving_fst (ν := Measure.infinitePi R.batches))

lemma W_meas_at (hf : F.bounded D) (hb : F.bonus = 0) (j : ℕ) (ht : t ∈ Icc 0 1) :
    Measurable (F.W j t) := by
  have hm := (measurable_W hf hb j).comp
    (measurable_id.prodMk (measurable_const (a := t)) (α := Sample))
  simpa only [Function.comp_def,id_eq,F.W_clamp _ _ ht] using hm

lemma same_price_law (hr : R.bounded B) (hf : F.bounded D) (hb : F.bonus = 0)
    (j : ℕ) (ht : t ∈ Icc 0 1) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ w, g (F.W j t w) ∂F.sample) = ∫ w, g (F.W j t w) ∂R.sample := by
  let embed (u : ℕ → ℝ) : Sample := (fun i => (u i,0), fun _ => (0,fun _ => (0,0)))
  let f (u : ℕ → ℝ) := g (F.W j t (embed u))
  have hm : Measurable f := hg.measurable.comp
    ((W_meas_at hf hb j ht).comp (show Measurable embed by unfold embed; fun_prop))
  have he {G : Game} {b : ℝ} (h : G.bounded b) :
      (∫ w, g (F.W j t w) ∂G.sample) =
        ∫ u, f u ∂Measure.infinitePi (fun _ : ℕ => uniform) := by
    rw [← (times_map h).map_eq,integral_map (times_map h).measurable.aemeasurable
      hm.aestronglyMeasurable]
    rfl
  exact (he hf).trans (he hr).symm

lemma levels_int (hr : R.bounded B) (f : Sample → ℝ) (K : ℝ) :
    IntegrableOn (fun y => R.sample.real {w | y ≤ f w}) (Ioc 0 K) := by
  have := sample_prob hr
  have hm : Antitone (fun y => R.sample.real {w | y ≤ f w}) :=
    fun _ _ h => measureReal_mono (fun _ hw => h.trans hw)
  refine Integrable.of_bound hm.measurable.aestronglyMeasurable 1 ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

lemma conditional_bound (hr : R.bounded B) (h0 : R.bonus = 0)
    (hc : R.finiteCount) (ha : R.active = F.active) (j : ℕ) (ht : t ∈ Icc 0 1)
    {g : ℝ → ℝ} {K : ℝ} (hm : Measurable (fun w => g (F.W j t w)))
    (hk : ∀ w, g (F.W j t w) ∈ Icc 0 K) :
    R.expiryProb * (∫ w, g (F.W j t w) ∂R.sample) ≤
      ∫ w, if R.H j t w then g (F.W j t w) else 0 ∂R.sample := by
  have := sample_prob hr
  let f := fun w => g (F.W j t w)
  let p := fun w => if R.H j t w then f w else 0
  have hh : Measurable (R.H j t) :=
    (measurable_H hr h0 j).comp (measurable_id.prodMk measurable_const)
  have hp : Measurable p := hm.ite (measurableSet_setOfPred.mpr hh) measurable_const
  have hi {u : Sample → ℝ} (hm : Measurable u) (hu : ∀ w, u w ∈ Icc 0 K) :
      (∫ w, u w ∂R.sample) = ∫ y in Ioc 0 K, R.sample.real {w | y ≤ u w} := by
    have hu' : Integrable u R.sample := Integrable.of_bound hm.aestronglyMeasurable K
      (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hu w).1]; exact (hu w).2)
    exact hu'.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun w => (hu w).1)
      (Eventually.of_forall fun w => (hu w).2)
  have hp' (w : Sample) : p w ∈ Icc 0 K := by
    unfold p
    split
    · exact hk w
    · exact ⟨le_rfl,(hk w).1.trans (hk w).2⟩
  change R.expiryProb * (∫ w, f w ∂R.sample) ≤ ∫ w, p w ∂R.sample
  rw [hi hm hk,hi hp hp',← integral_const_mul]
  refine integral_mono_ae ((levels_int hr f K).integrable.const_mul _)
    (levels_int hr p K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  let A := {s : ℕ → Bool | y ≤ g (F.v {i | s i = true} (1-t))}
  have he (w : Sample) : R.observedPending j t w ∈ A ↔ y ≤ f w := by
    simp [A,observedPending,f,W,Game.pending,without,ha]
  have hα := Survival.expiry_le hr hc h0.ge j
  have hs := Survival.conditional hr j ht A
  simp only [he,prob] at hs
  refine (mul_le_mul_of_nonneg_right hα measureReal_nonneg).trans (hs.trans ?_)
  exact measureReal_mono fun w hw => by simpa [p,hw.2] using hw.1

end Sharp.PS.Restore
