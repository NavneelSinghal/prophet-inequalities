module

public import ProphetSecretary.Proofs.Fixed.InformationWeights
public import ProphetSecretary.Proofs.Games.FiniteTime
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

namespace Info

variable {G : Game} {r : Policy}

def point (w : Sample) (j : ℕ) : Event := ((w.1 j).1,j+1,(w.1 j).2)

theorem events (G : Game) {w : Sample} (he : stream w = ∅) :
    G.events w = point w '' G.active := by simp [Game.events,he]; rfl

theorem legal_finite (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0)
    (hd : ∀ e : Sample → Event, Measurable e →
      MeasurableSet {z : ℝ × Sample | e z.2 ∈ G.candidates r z}) :
    G.Legal r := by
  have := sample_prob h
  apply legal_of_decisions hd
  filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
    (PS.Clocks.empty_stream h hν)] with z hz hn
  have hc : (G.candidates r z).Finite := by
    refine Set.Finite.subset ?_ (show G.candidates r z ⊆ G.events z.2 from fun _ hh => hh.1)
    rw [events G hz]
    exact hf.image _
  obtain ⟨e,he,ht⟩ := exists_min_image _ Prod.fst hc hn
  exact ⟨e,he,ht⟩

theorem zero_mem (h : F.base) : 0 ∈ F.E.G.active := h.2.2.2.1
theorem zero_law (h : F.base) : F.E.G.law 0 = Measure.dirac F.d := h.2.2.2.2.1
theorem rate_one (h : F.base) : F.E.G.J = 1 := h.1.2.1
theorem bonus_zero (h : F.base) : F.E.G.bonus = 0 := h.1.1.2.1

theorem seen (h : F.base) (w : Sample) (e : Event) :
    (∃ b, (b ∈ F.E.G.events w ∧ b.1 < e.1) ∧ source b = 1) ↔ (w.1 0).1 < e.1 := by
  constructor
  · rintro ⟨_,⟨⟨i,hi,rfl⟩ | ⟨z,hz,rfl⟩,ht⟩,he⟩
    · have he' : i+1 = 1 := he
      simpa only [show i = 0 by omega] using ht
    · exact (Nat.zero_ne_one he).elim
  exact fun ht => ⟨point w 0,⟨Or.inl ⟨0,zero_mem h,rfl⟩,ht⟩,rfl⟩

theorem test_legal (h : F.base) (hr : Regular F) : F.E.G.Legal F.test := by
  obtain ⟨B,hB⟩ := h.1.1.1
  apply legal_finite hB h.2.2.1 h.2.1
  intro e he
  suffices hh : MeasurableSet {w | e w ∈ eligible F.test 0 (F.E.G.events w)} from
    measurable_snd hh
  simp only [eligible,mem_ofPred_eq,test,seen h]
  simp only [mul_ite,add_ite,ofPred_and]
  refine (F.E.G.measurable_event he).inter ?_
  have h₀ := measurableSet_eq_fun he.snd.fst (measurable_const (a := (1:ℕ)))
  have ht := measurableSet_lt ((measurable_pi_apply 0).comp
    (measurable_fst (α := ℕ → Pair) (β := ℕ → Batch))).fst he.fst
  rw [measurableSet_setOfPred]
  exact Measurable.ite h₀
    (measurableSet_setOfPred.mp (measurableSet_le (by unfold remaining; fun_prop) measurable_const))
    (measurableSet_setOfPred.mp (measurableSet_lt
      (Measurable.ite ht ((post_meas hr).comp he.fst) ((pre_meas hr).comp he.fst)) he.snd.snd))

def post (F : Reduction) (t : ℝ) : Policy := fun _ _ e =>
  F.d+F.G*F.plan.v (remaining (PS.Next.advance t e)) < amount e

theorem post_legal (h : F.base) (hr : Regular F) (A : Finset ℕ) (ht : t ∈ Ico 0 1) :
    (F.E.G.subset A (1-t)).Legal (post F t) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1⟩
  apply legal_finite (bounded_subset hB _ hs)
    (A.finite_toSet.subset inter_subset_right) (by simp [Game.subset,h.2.1])
  intro e he
  exact (measurable_snd ((F.E.G.subset A (1-t)).measurable_event he)).inter
    (measurableSet_lt ((post_meas hr).comp
      (measurable_const.add (measurable_const.mul (he.fst.comp measurable_snd))))
      (he.snd.snd.comp measurable_snd))

def paid (G : Game) (r : Policy) (w : Sample) := G.score (G.play r (0,w))

theorem paid_meas (hr : G.Legal r) : Measurable (paid G r) :=
  G.measurable_score.comp (hr.1.comp (measurable_const.prodMk measurable_id))

theorem paid_int (h : G.bounded B) (hr : G.Legal r)
    (hs : ∀ u E e, r u E e = r 0 E e) : Integrable (paid G r) G.sample := by
  have := sample_prob h
  rw [← (measurePreserving_snd (μ := uniform)).integrable_comp (paid_meas hr).aestronglyMeasurable]
  have he : paid G r ∘ Prod.snd = fun z : ℝ × Sample => G.score (G.play r z) := by
    funext z
    have hh : eligible r 0 (G.events z.2) = eligible r z.1 (G.events z.2) := by
      ext e
      exact and_congr_right fun _ => (hs _ _ _).symm.to_iff
    simp only [Function.comp_apply,paid,play,hh]
  rw [he]
  exact integrable_score h hr

theorem paid_value (h : G.bounded B) (hr : G.Legal r)
    (hs : ∀ u E e, r u E e = r 0 E e) : (∫ w, paid G r w ∂G.sample) = G.value r := by
  have := sample_prob h
  rw [← integral_pull (measurePreserving_snd (μ := uniform)) (paid_meas hr)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hh : eligible r 0 (G.events z.2) = eligible r z.1 (G.events z.2) := by
    ext e
    exact and_congr_right fun _ => (hs _ _ _).symm.to_iff
  simp only [paid,play,hh]

end Info
end Sharp.Fixed.Gain
