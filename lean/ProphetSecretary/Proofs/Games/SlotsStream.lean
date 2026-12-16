module

public import ProphetSecretary.Proofs.Games.SlotsBatch
public import ProphetSecretary.Proofs.Games.Play
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp

variable {G : Game} {B : ℝ} {ν : Law}

namespace PS.Slots
open Game

def trimArray (w : ℕ → Batch) : ℕ → Batch := fun k => trimBatch (w k)
def trimSample : Sample → Sample := Prod.map id trimArray
def trimSeed : ℝ × Sample → ℝ × Sample := Prod.map id trimSample

theorem measurable_trimArray : Measurable trimArray :=
  Measurable.of_eval fun k => measurable_trimBatch.comp (measurable_pi_apply k)

theorem measurable_trimSample : Measurable trimSample :=
  measurable_id.prodMap measurable_trimArray

theorem measurable_trimSeed : Measurable trimSeed :=
  measurable_id.prodMap measurable_trimSample

theorem events_trim (G : Game) (ω : Sample) : G.events (trimSample ω) = G.events ω := by
  simp [events, stream, trimSample, trimArray, cloud_trimBatch]

theorem play_trim (G : Game) (r : Policy) (z : ℝ × Sample) :
    G.play r (trimSeed z) = G.play r z := by
  simp [play, trimSeed, events_trim]

theorem band_factor (hν : positiveMarks ν B) :
    (∏' k, ENNReal.ofReal (exp (-(ν.restrict (band k)).real univ))) =
      ENNReal.ofReal (exp (-ν.real univ)) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have he (μ : Law) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Ioc 0 B) :
      maxLaw μ (Iic 0) = ENNReal.ofReal (exp (-μ.real univ)) := by
    have hh : Ioi (0 : ℝ) =ᵐ[μ] univ := hμ.mono fun _ hx => iff_of_true hx.1 trivial
    rw [maxLaw_Iic _ le_rfl,measureReal_def,measure_congr hh]
    rfl
  rw [← he ν hν.2, ← (band_hasProd ν le_rfl).tprod_eq]
  exact tprod_congr fun _ => (he _ (ae_restrict_of_ae hν.2)).symm

theorem array_le (h : G.bounded B) (hν : positiveMarks ν B) :
    ENNReal.ofReal (exp (-ν.real univ)) • (Measure.infinitePi G.batches).map trimArray ≤
      (Measure.infinitePi (G.addStream ν).batches).map trimArray := by
  have h' := bounded_addStream h hν
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have := batches_prob h
  have := batches_prob h'
  have hp (H : Game) (hH : H.bounded B) (i : ℕ) :
      IsProbabilityMeasure ((H.batches i).map trimBatch) :=
    (Measure.isProbabilityMeasure_map_iff measurable_trimBatch.aemeasurable).mpr (batches_prob hH i)
  have := hp G h
  have := hp _ h'
  unfold trimArray
  rw [Measure.infinitePi_map_pi _ (f:=fun _ => trimBatch) (fun _ => measurable_trimBatch),
    Measure.infinitePi_map_pi _ (f:=fun _ => trimBatch) (fun _ => measurable_trimBatch),
    ← band_factor hν]
  apply infinitePi_le
  intro k
  have := band_finite h k
  simp only [batches, addStream, Measure.restrict_add]
  exact trimmed_batch_le _ _

theorem trimProd {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {ρ σ : Measure β}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] {f : β → β} (hf : Measurable f)
    {c : ℝ≥0∞} (h : c • ρ.map f ≤ σ.map f) :
    c • (μ.prod ρ).map (Prod.map id f) ≤ (μ.prod σ).map (Prod.map id f) := by
  have : IsProbabilityMeasure (ρ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (σ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [← Measure.map_prod_map _ _ measurable_id hf, ← Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_id]
  exact prod_le_right μ h

/-- Adding an independent finite stream preserves a common part of the law
of all observations. Unused array entries are hidden before comparing laws. -/
theorem trimmed_le (h : G.bounded B) (hν : positiveMarks ν B) :
    ENNReal.ofReal (exp (-ν.real univ)) • (uniform.prod G.sample).map trimSeed ≤
      (uniform.prod (G.addStream ν).sample).map trimSeed := by
  have h' := bounded_addStream h hν
  have := sample_prob h
  have := sample_prob h'
  have := batches_prob h
  have := batches_prob h'
  have := clocks_prob h
  apply trimProd uniform measurable_trimSample
  exact trimProd (Measure.infinitePi G.clocks) measurable_trimArray (array_le h hν)

end PS.Slots

namespace Game

/-- Only act if no earlier event was acceptable. The decision uses only
the past and the present. This modification preserves play even on arrays
where the acceptable times have no least member. -/
def earliest (r : Policy) : Policy :=
  fun u E e => r u E e ∧ ∀ b ∈ eligible r u E, e.1 ≤ b.1

theorem mem_earliest (r : Policy) (u : ℝ) (E : Set Event) (e : Event) :
    e ∈ eligible (earliest r) u E ↔ firstIn (eligible r u E) e := by
  have he (b : Event) (hb : b.1 < e.1) :
      {a ∈ {a ∈ E | a.1 < e.1} | a.1 < b.1} = {a ∈ E | a.1 < b.1} := by
    ext a
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hb⟩,h.2⟩⟩
  constructor
  · rintro ⟨hE,hr,hn⟩
    refine ⟨⟨hE,hr⟩,fun b hb => le_of_not_gt fun hbe => ?_⟩
    exact hbe.not_ge (hn b ⟨⟨hb.1,hbe⟩,by rw [he b hbe]; exact hb.2⟩)
  · rintro ⟨⟨hE,hr⟩,hn⟩
    refine ⟨hE,hr,fun b hb => hn b ⟨hb.1.1,?_⟩⟩
    rw [← he b hb.1.2]
    exact hb.2

theorem firstIn_earliest (r : Policy) (u : ℝ) (E : Set Event) (e : Event) :
    firstIn (eligible (earliest r) u E) e ↔ firstIn (eligible r u E) e :=
  ⟨fun h => (mem_earliest _ _ _ _).mp h.1,fun h => ⟨(mem_earliest _ _ _ _).mpr h,
    fun b hb => h.2 b ((mem_earliest _ _ _ _).mp hb).1⟩⟩

theorem play_earliest (G : Game) (r : Policy) : G.play (earliest r) = G.play r := by
  funext z
  have he : firstIn (eligible (earliest r) z.1 (G.events z.2)) =
      firstIn (eligible r z.1 (G.events z.2)) :=
    funext fun _ => propext (firstIn_earliest _ _ _ _)
  unfold play first
  simp only [he]

/-- Every legal policy can be evaluated under any other stream law with
the same active set. This uses the all-array measurability in Game.Legal.
The first acceptable time is now attained on every nonempty path. -/
theorem legal_earliest {H : Game} (ha : G.active = H.active) {r : Policy}
    (hr : G.Legal r) : H.Legal (earliest r) := by
  have he : H.events = G.events := by unfold events; rw [ha]
  refine legal_of_decisions ?_ (.of_forall fun z hn => ?_)
  · intro e hm
    simp only [candidates,he,mem_earliest,firstIn]
    have hall (z : ℝ × Sample) :
        (∀ b ∈ eligible r z.1 (G.events z.2), (e z.2).1 ≤ b.1) ↔
          ∀ i, readEvent z.2 i ∈ eligible r z.1 (G.events z.2) →
            (e z.2).1 ≤ (readEvent z.2 i).1 := by
      refine ⟨fun h i => h _,fun h b hb => ?_⟩
      obtain ⟨i,_,rfl⟩ := mem_events.mp hb.1
      exact h i hb
    simp_rw [hall]
    rw [measurableSet_setOfPred]
    refine (measurableSet_setOfPred.mp (hr.2.1 e hm)).and (Measurable.forall fun i => ?_)
    exact (measurableSet_setOfPred.mp (hr.2.1 _ (measurable_readEvent i))).imp
      (measurableSet_setOfPred.mp (measurableSet_le (hm.fst.comp measurable_snd)
        ((measurable_readEvent i).fst.comp measurable_snd)))
  · obtain ⟨e,he'⟩ := hn
    exact ⟨e,(firstIn_earliest _ _ _ _).mpr ((mem_earliest _ _ _ _).mp he')⟩

theorem score_nonneg_ae (h : G.bounded B) (hb : G.bonus = 0) (r : Policy) :
    ∀ᵐ z ∂uniform.prod G.sample, 0 ≤ G.score (G.play r z) := by
  have ha := amounts_ae h (p:=fun x => 0 ≤ x) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
    (h.2.2.2.1.mono fun _ hx => hx.1)
  have := sample_prob h
  have hp := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
  filter_upwards [hp.ae ha,hp.ae (times_ae h)] with z hz ht
  rcases G.play_mem_or_expiry r z with he|he
  · rw [score,hb,zero_mul,add_zero]
    exact add_nonneg (hz _ he) (mul_nonneg h.2.1 (le_min zero_le_one (ht _ he).1.le))
  · simpa [he,score_expiry,hb] using h.2.1

open PS.Slots

theorem expectation_addStream (h : G.bounded B) (hν : positiveMarks ν B)
    (f : ℝ × Sample → ℝ) (hf : Measurable f) (ht : ∀ z, f (trimSeed z) = f z)
    (hi : Integrable f (uniform.prod (G.addStream ν).sample))
    (h0 : ∀ᵐ z ∂uniform.prod (G.addStream ν).sample, 0 ≤ f z) :
    exp (-ν.real univ) * (∫ z, f z ∂uniform.prod G.sample) ≤
      ∫ z, f z ∂uniform.prod (G.addStream ν).sample := by
  have htm := measurable_trimSeed
  have hi' : Integrable f ((uniform.prod (G.addStream ν).sample).map trimSeed) := by
    rw [integrable_map_measure hf.aestronglyMeasurable htm.aemeasurable]
    simpa [Function.comp_def,ht] using hi
  have h0' : 0 ≤ᵐ[(uniform.prod (G.addStream ν).sample).map trimSeed] f := by
    rw [Filter.EventuallyLE]
    simp only [Pi.zero_apply]
    rw [ae_map_iff htm.aemeasurable (measurableSet_le measurable_const hf)]
    simpa [ht] using h0
  have he := integral_mono_measure (trimmed_le h hν) h0' hi'
  rw [integral_smul_measure, ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,
    integral_map htm.aemeasurable hf.aestronglyMeasurable,
    integral_map htm.aemeasurable hf.aestronglyMeasurable] at he
  simpa only [ht] using he

theorem value_addStream (h : G.bounded B) (hν : positiveMarks ν B) (hb : G.bonus = 0)
    {r : Policy} (hr : (G.addStream ν).Legal r) :
    |(G.addStream ν).value r - G.value r| ≤ (B+G.J) * ν.real univ := by
  let H := G.addStream ν
  let K := B + G.J
  have hH := bounded_addStream h hν
  have := sample_prob h
  have := sample_prob hH
  let f := fun z => H.score (H.play r z)
  have hf : Measurable f := H.measurable_score.comp hr.1
  have hi : Integrable f (uniform.prod H.sample) := integrable_score hH hr
  have ht (z) : f (trimSeed z) = f z := by simp [f,play_trim]
  have hl := expectation_addStream h hν f hf ht hi (score_nonneg_ae hH hb r)
  have hu := expectation_addStream h hν (fun z => K-f z) (measurable_const.sub hf)
    (fun z => by rw [ht]) ((integrable_const K).sub hi)
    ((score_bounds_ae hH r).mono fun z hz => sub_nonneg.mpr <| (le_abs_self _).trans <| by
      rw [show (G.addStream ν).bonus = 0 from hb, abs_zero,add_zero] at hz
      exact hz)
  have hg := legal_earliest (G:=H) (H:=G) rfl hr
  have hi' : Integrable f (uniform.prod G.sample) := by
    have hi' := integrable_score h hg
    rw [play_earliest] at hi'
    exact hi'
  rw [integral_sub (integrable_const _) hi', integral_sub (integrable_const _) hi,
    integral_const,integral_const] at hu
  simp only [probReal_univ,one_smul] at hu
  let a := G.value r
  let b := H.value r
  let p := exp (-ν.real univ)
  change p * a ≤ b at hl
  change p * (K - a) ≤ K - b at hu
  have ha : a ≤ K := by
    have hu' := value_upper h hg
    unfold value at hu'
    rw [play_earliest,hb,abs_zero,add_zero] at hu'
    exact hu'
  have ha' : 0 ≤ a := integral_nonneg_of_ae (score_nonneg_ae h hb r)
  have hp : 0 ≤ 1 - p :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
  have hk : 0 ≤ K := add_nonneg h.1 h.2.1
  have he : 1 - p ≤ ν.real univ := by
    unfold p
    linarith [add_one_le_exp (-ν.real univ)]
  change |b-a| ≤ K * _
  refine le_trans (b:=K*(1-p)) (abs_sub_le_iff.mpr ⟨?_,?_⟩) (mul_le_mul_of_nonneg_left he hk)
  · nlinarith [mul_nonneg ha' hp]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) hp]

/-- A finite extra stream can change the online value by at most the
payoff bound times its total rate. This suffices for the rate change at
the end of Lemma lem:slots in ps/limits.tex, including a zero starting rate. -/
theorem V_addStream (h : G.bounded B) (hν : positiveMarks ν B) (hb : G.bonus = 0) :
    |(G.addStream ν).V - G.V| ≤ (B+G.J) * ν.real univ := by
  let H := G.addStream ν
  have hH := bounded_addStream h hν
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor
  · refine csSup_le ⟨_,wait,H.wait_legal,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    have hu := value_le_V h (legal_earliest (G:=H) (H:=G) rfl hr)
    unfold value at hu
    rw [play_earliest] at hu
    have he := (abs_sub_le_iff.mp (value_addStream h hν hb hr)).1
    exact (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl hu)
  · refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    have hr' := legal_earliest (G:=G) (H:=H) rfl hr
    have he := (abs_sub_le_iff.mp (value_addStream h hν hb hr')).2
    have hu := (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl (value_le_V hH hr'))
    unfold value at hu
    rw [play_earliest] at hu
    exact hu

end Game

end Sharp
