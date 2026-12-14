module

public import ProphetSecretary.Proofs.Fixed.GainIntegral
public import ProphetSecretary.Proofs.Fixed.Regular
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.SlotsTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Gain
open Loss Reduction Game

variable {F : Reduction} {A S : Finset ℕ} {s t B : ℝ} {i : ℕ}

/-! fix.tex:395–416. On a given pending set, the remaining clocks
are independent rescaled uniforms. The clocks and marks of the
other labels enter only through the probabilities of failing the
earlier price tests. -/

namespace Info
open PS.Next

abbrev Pair := ℝ × ℝ
def view (A : Finset ℕ) (w : Sample) (j : A) := w.1 j
def future (A : Finset ℕ) (t : ℝ) (w : Sample) (j : A) := later t (w.1 j)
def slice (S A : Finset ℕ) (t : ℝ) (E : Set Pair) : Set Sample :=
  {w | (∀ i ∈ A, t < (w.1 i).1) ∧ (∀ i ∈ S \ A, w.1 i ∈ E)}

variable {G : Game} {E : Set Pair}

theorem slice_meas (S A : Finset ℕ) (t : ℝ) (hE : MeasurableSet E) :
    MeasurableSet (slice S A t E) := by
  unfold slice
  simp only [ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst).fst).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply i).comp measurable_fst) hE)

theorem view_meas (A : Finset ℕ) : Measurable (view A) :=
  Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_fst

theorem future_meas (A : Finset ℕ) (t : ℝ) : Measurable (future A t) :=
  Measurable.of_eval fun j => (later_meas t).comp
    ((measurable_pi_apply j.val).comp measurable_fst)

theorem cube (h : G.bounded B) (S : Finset ℕ) (D : ℕ → Set Pair)
    (hm : ∀ i ∈ S, MeasurableSet (D i)) :
    G.sample {w | ∀ i ∈ S, w.1 i ∈ D i} = ∏ i ∈ S, G.clocks i (D i) := by
  have := clocks_prob h
  have := batches_prob h
  let m := Measure.infinitePi G.batches
  let mp := measurePreserving_fst (μ := Measure.infinitePi G.clocks) (ν := m)
  exact (mp.measure_preimage (s := (S : Set ℕ).pi D)
    (MeasurableSet.pi S.countable_toSet hm).nullMeasurableSet).trans (Measure.infinitePi_pi _ hm)

def coeff (G : Game) (S A : Finset ℕ) (t : ℝ) (E : Set Pair) : ℝ≥0∞ :=
  (∏ i ∈ S \ A, G.clocks i E) * (ENNReal.ofReal (1-t))^A.card

theorem slice_map (h : G.bounded B) (hS : ↑S ⊆ G.active) (hA : A ⊆ S)
    (ht : t ∈ Ico 0 1) (hE : MeasurableSet E) :
    (G.sample.restrict (slice S A t E)).map (view A) =
      coeff G S A t E • ((G.subset A (1-t)).sample.map (future A t)) := by
  have := sample_prob h
  let H := G.subset A (1-t)
  have hH : H.bounded B := bounded_subset h _ ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1⟩
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) generateFrom_pi.symm
    isPiSystem_pi (iUnion_const _) (fun _ => ⟨fun _ => univ,fun _ _ => .univ, Set.pi_univ _⟩)
    (fun _ => measure_ne_top _ _)
  rintro _ ⟨D,hD,rfl⟩
  have hm : ∀ j, MeasurableSet (D j) := fun j => hD j (mem_univ _)
  let U (i : ℕ) := if hi : i ∈ A then D ⟨i,hi⟩ else univ
  have hU (i : ℕ) : MeasurableSet (U i) := by unfold U; split; exact hm _; exact .univ
  let V (i : ℕ) := if i ∈ A then U i ∩ (Ioi t ×ˢ univ) else E
  have hV (i : ℕ) : MeasurableSet (V i) := by
    unfold V
    split
    · exact (hU _).inter (measurableSet_Ioi.prod .univ)
    · exact hE
  have hpre : view A ⁻¹' (univ.pi D) ∩ slice S A t E =
      {w | ∀ i ∈ S, w.1 i ∈ V i} := by
    ext w
    constructor
    · rintro ⟨hw,ha,he⟩ i hi
      by_cases hx : i ∈ A
      · simp only [V,U,ite_eq_left hx,dite_eq_left hx]
        exact ⟨hw ⟨i,hx⟩ (mem_univ _),ha i hx,mem_univ _⟩
      · simpa only [V,ite_eq_right hx] using he i (Finset.mem_sdiff.mpr ⟨hi,hx⟩)
    · intro hw
      have hh (i : ℕ) (hi : i ∈ A) : w.1 i ∈ D ⟨i,hi⟩ ∧ t < (w.1 i).1 := by
        simpa [V,U,hi] using hw i (hA hi)
      refine ⟨fun j _ => (hh _ j.property).1,fun i hi => (hh i hi).2,fun i hi => ?_⟩
      obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
      simpa only [V,ite_eq_right hni] using hw i hi
  have hpre' : future A t ⁻¹' (univ.pi D) =
      {w | ∀ i ∈ A, w.1 i ∈ later t ⁻¹' U i} := by
    ext w
    exact ⟨fun hw i hi => by
      simpa only [mem_preimage,future,U,dite_eq_left hi] using hw ⟨i,hi⟩ (mem_univ _),
      fun hw i _ => by
        simpa only [mem_preimage,future,U,dite_eq_left i.property] using hw i i.property⟩
  have he (i : ℕ) (hi : i ∈ A) :
      G.clocks i (V i) = ENNReal.ofReal (1-t) * H.clocks i (later t ⁻¹' U i) := by
    have hg : i ∈ G.active := hS (hA hi)
    have hh : i ∈ H.active := ⟨hg,hi⟩
    have := (h.2.2.1 i hg).1.1
    unfold V
    rw [ite_eq_left hi,← Measure.restrict_apply (hU i),clocks,ite_eq_left hg,clocks,
      ite_eq_left hh,later_map _ ht,smul_apply,smul_eq_mul,Measure.map_apply (later_meas _) (hU i)]
    rfl
  have hD' : MeasurableSet (univ.pi D) := .pi (countable_univ) (fun i _ => hm i)
  rw [Measure.map_apply (view_meas _) hD',Measure.restrict_apply (view_meas _ hD'),hpre,
    cube h S V (fun i _ => hV i),smul_apply,smul_eq_mul,
    Measure.map_apply (future_meas _ _) hD',hpre',
    cube hH A (fun i => later t ⁻¹' U i) (fun i _ => later_meas t (hU i)),
    ← Finset.prod_sdiff hA,Finset.prod_congr (s₂ := A) rfl he, Finset.prod_mul_distrib,
    Finset.prod_const,coeff,mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  exact fun i hi => by unfold V; rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]

end Info
end Sharp.Fixed.Gain
