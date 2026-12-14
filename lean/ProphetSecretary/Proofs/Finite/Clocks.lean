module

public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Finite.Bellman
public import Mathlib.Data.Fin.Tuple.Sort

/-! A finite game on independent clocks. Labels are indexed by an
arbitrary injection, since slots prepend new labels to the background. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.PS.Clocks

variable {n : ℕ} {a : Fin n ↪ ℕ} {X : Family n} {G : Game} {B : ℝ}

structure Realizes (G : Game) (X : Family n) (a : Fin n ↪ ℕ) : Prop where
  active : G.active = range a
  law : ∀ i, G.law (a i) = X i
  stream : G.ν = 0

def clocks (n : ℕ) := Measure.pi (fun _ : Fin n => uniform)

def times (a : Fin n ↪ ℕ) (ω : Sample) (i : Fin n) := (ω.1 (a i)).1
def marks (a : Fin n ↪ ℕ) (ω : Sample) (i : Fin n) := (ω.1 (a i)).2

theorem finite_projection (μ : ℕ → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (a : Fin n ↪ ℕ) :
    MeasurePreserving (fun w : ℕ → ℝ × ℝ => fun i => w (a i))
      (Measure.infinitePi μ) (Measure.pi (fun i => μ (a i))) := by
  let e := Equiv.ofInjective a a.injective
  let : Fintype (range a) := Fintype.ofEquiv _ e
  have hp : MeasurePreserving (range a).domRestrict (Measure.infinitePi μ)
      (Measure.pi fun j : range a => μ j) :=
    ⟨by fun_prop, by rw [Measure.infinitePi_map_restrict',Measure.infinitePi_eq_pi]⟩
  have he := (measurePreserving_piCongrLeft (fun j : range a => μ j) e).symm _
  exact he.comp hp

theorem projection (h : G.bounded B) (hr : Realizes G X a) (ho : ∀ i, Offer (X i)) :
    MeasurePreserving (fun ω => (times a ω, marks a ω)) G.sample
      ((clocks n).prod (Measure.pi X)) := by
  have := Game.clocks_prob h
  have := Game.batches_prob h
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (ho i).1
  have he : (fun i => G.clocks (a i)) = fun i => uniform.prod (X i) := by
    funext i
    have hi : a i ∈ G.active := hr.active.symm ▸ ⟨i,rfl⟩
    simp [Game.clocks,hi,hr.law]
  have hp := (finite_projection G.clocks a).comp
      (measurePreserving_fst (ν := Measure.infinitePi G.batches))
  rw [he] at hp
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => uniform) X).comp hp

theorem zero_count : ∀ᵐ b ∂batchLaw 0, b.1 = 0 := by
  have ha : ∀ᵐ j ∂poissonMeasure 0, j = 0 := by
    change (poissonMeasure 0) ({0} : Set ℕ)ᶜ = 0
    rw [prob_compl_eq_zero_iff (measurableSet_singleton _)]
    simp [poissonMeasure_singleton]
  unfold batchLaw
  simp only [FunLike.coe_zero,Pi.zero_apply,ENNReal.toNNReal_zero]
  exact measurePreserving_fst.quasiMeasurePreserving.ae ha

theorem empty_stream (h : G.bounded B) (hs : G.ν = 0) :
    ∀ᵐ ω ∂G.sample, stream ω = ∅ := by
  have empty (k : ℕ) : ∀ᵐ ω ∂G.sample, (ω.2 k).1 = 0 := by
    apply (Game.batch_marginal h k).quasiMeasurePreserving.ae (p := fun b => b.1 = 0)
    simpa [Game.batches,hs] using zero_count
  filter_upwards [ae_all_iff.mpr empty] with ω hw
  simp [stream,cloud,hw]

def points (a : Fin n ↪ ℕ) (t x : Fin n → ℝ) : Set Event :=
  range fun i => (t i, a i + 1, x i)

theorem events_eq (hr : Realizes G X a) (ω : Sample) (hs : stream ω = ∅) :
    G.events ω = points a (times a ω) (marks a ω) := by
  simp [Game.events,hr.active,hs,points,times,marks]
  exact (Set.range_comp _ _).symm


theorem prophet_eq (h : G.bounded B) (hr : Realizes G X a) (ho : ∀ i, Offer (X i)) :
    G.P = G.J + prophet X := by
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (ho i).1
  have : IsProbabilityMeasure (clocks n) := by unfold clocks; infer_instance
  have mp : MeasurePreserving (marks a) G.sample (Measure.pi X) :=
    measurePreserving_snd.comp (projection h hr ho)
  let f := fun x : Fin n → ℝ => sSup (insert 0 (range x))
  have hf : Measurable f := Slots.measurable_vectorMax
  unfold Game.P prophet
  congr 1
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [empty_stream h hr.stream] with ω hs
  unfold Game.M maximum
  rw [events_eq hr ω hs,points,← Set.range_comp]
  rfl

def encode (a : Fin n ↪ ℕ) (t x : Fin n → ℝ) : Sample :=
  (fun j => if hj : ∃ i, a i = j then (t hj.choose,x hj.choose) else (0,0),
   fun _ => (0,fun _ => (0,0)))

theorem encode_at (a : Fin n ↪ ℕ) (t x : Fin n → ℝ) (i : Fin n) :
    (encode a t x).1 (a i) = (t i,x i) := by
  simp [encode]

theorem measurable_encode (a : Fin n ↪ ℕ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => encode a z.1 z.2) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_const
  by_cases hj : ∃ i, a i = j
  · simp only [hj,dite_true]
    fun_prop
  · simp [hj]

theorem encode_events (hr : Realizes G X a) (t x : Fin n → ℝ) :
    G.events (encode a t x) = points a t x := by
  have hs : stream (encode a t x) = ∅ := by simp [stream,cloud,encode]
  rw [events_eq hr _ hs]
  simp [points,times,marks,encode_at]

def result (G : Game) (a : Fin n ↪ ℕ) (r : Policy) (t x : Fin n → ℝ) (u : ℝ) :=
  G.score (G.play r (u,encode a t x))

theorem integral_score (h : G.bounded B) (hr : Realizes G X a) (ho : ∀ i, Offer (X i))
    {r : Policy} (hl : G.Legal r) :
    G.value r = (∫ t, ∫ x, ∫ u, result G a r t x u ∂uniform ∂Measure.pi X ∂clocks n) ∧
    Integrable (fun t => ∫ x, ∫ u, result G a r t x u ∂uniform ∂Measure.pi X) (clocks n) := by
  have := Game.sample_prob h
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (ho i).1
  have : IsProbabilityMeasure (clocks n) := by unfold clocks; infer_instance
  let f := fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => result G a r z.1.1 z.1.2 z.2
  have hf : Measurable f := G.measurable_score.comp (hl.1.comp
    (measurable_snd.prodMk ((measurable_encode a).comp measurable_fst)))
  have mp := (projection h hr ho).prod (MeasurePreserving.id uniform)
  have he : f ∘ Prod.map (fun ω => (times a ω, marks a ω)) id =ᵐ[G.sample.prod uniform]
      (fun z : Sample × ℝ => G.score (G.play r z.swap)) := by
    filter_upwards [(measurePreserving_fst (ν := uniform)).quasiMeasurePreserving.ae
      (empty_stream h hr.stream)] with z hz
    change G.score (G.play r (z.2, encode a (times a z.1) (marks a z.1))) = _
    simp only [Game.play,encode_events hr,events_eq hr z.1 hz,Prod.swap]
  have hi := (mp.integrable_comp hf.aestronglyMeasurable).mp
    ((Game.integrable_score h hl).swap.congr he.symm)
  have hi' := hi.integral_prod_left
  refine ⟨?_,hi'.integral_prod_left⟩
  unfold Game.value
  rw [← integral_prod_swap,← integral_congr_ae he]
  change (∫ z, f (Prod.map _ _ z) ∂G.sample.prod uniform) = _
  rw [← integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hf.aestronglyMeasurable),
    mp.map_eq,integral_prod f hi,integral_prod _ hi']



theorem distinct (n : ℕ) : ∀ᵐ t ∂clocks n, Function.Injective t := by
  suffices hh : ∀ i j : Fin n, ∀ᵐ t ∂clocks n, t i = t j → i = j by
    exact (ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))).mono fun _ ht i j => ht i j
  intro i j
  by_cases hij : j = i
  · exact .of_forall fun _ _ => hij.symm
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
    let mp := measurePreserving_piFinSuccAbove (fun _ => uniform) i
    have hu : ∀ᵐ z ∂uniform.prod (clocks n), z.1 ≠ z.2 k := by
      have : IsProbabilityMeasure (clocks n) := by unfold clocks; infer_instance
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)).compl).mpr
      exact .of_forall fun x => (measurePreserving_eval (fun _ : Fin n => uniform) k).quasiMeasurePreserving.ae
        (p := fun y => x ≠ y) (ae_restrict_of_ae (by simp [ae_iff]))
    exact (mp.quasiMeasurePreserving.ae hu).mono fun _ h h' => (h h').elim

def assign (t : Fin n → ℝ) (σ : Order n) := t ∘ σ.symm

theorem assign_preserves (σ : Order n) :
    MeasurePreserving (fun t => assign t σ) (clocks n) (clocks n) := by
  have he : (fun t => assign t σ) = (MeasurableEquiv.piCongrLeft
      (fun _ => ℝ) σ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ)) := by
    funext t j
    obtain ⟨k,rfl⟩ := σ.surjective j
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    simp [assign]
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ => uniform) σ

theorem sum_sorted (f : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    (∑ σ : Order n, f (assign t σ)) =
      ∑ σ : Order n, f (assign (t ∘ Tuple.sort t) σ) := by
  let e := Equiv.mulRight (Tuple.sort t)
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  congr 1
  funext i
  refine congrArg t ?_
  apply σ.injective
  simp only [Equiv.apply_symm_apply]
  exact ((σ * Tuple.sort t).apply_symm_apply i).symm

theorem integral_sorted (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (clocks n)) :
    (Fintype.card (Order n) : ℝ) * (∫ t, f t ∂clocks n) =
      ∫ t, ∑ σ : Order n, f (assign (t ∘ Tuple.sort t) σ) ∂clocks n := by
  simp_rw [← sum_sorted]
  rw [integral_finsetSum _ (f := fun σ t => f (assign t σ))
    (fun σ _ => (assign_preserves σ).integrable_comp_of_integrable hf)]
  have he (σ : Order n) : (∫ x, f (assign x σ) ∂clocks n) = ∫ x, f x ∂clocks n := by
    have mp := assign_preserves σ
    rw [← integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hf.aestronglyMeasurable),
      mp.map_eq]
  simp [he]


end Sharp.PS.Clocks
