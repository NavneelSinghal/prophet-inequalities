module

public import ProphetSecretary.Proofs.IID.Batch
public import ProphetSecretary.Extremal
import Mathlib.Tactic.Linarith

/-! Marginal laws for the independent clocks, labels and Poisson batches. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory
open scoped Classical ENNReal NNReal Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B : ℝ}

theorem band_measurable (k : ℕ) : MeasurableSet (band k) := by
  match k with
  | 0 => exact measurableSet_singleton _
  | 1 => exact measurableSet_Ioi
  | _+2 => exact measurableSet_Ioc

theorem stream_le_intensity (G : Game) : G.ν ≤ G.intensity := by
  intro s
  rw [intensity, add_apply]
  exact le_add_right le_rfl

theorem band_finite (h : G.bounded B) (k : ℕ) :
    IsFiniteMeasure (G.ν.restrict (band k)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  have hs : ∀ x : ℝ, 0 < x → G.ν (Ioi x) < ⊤ :=
    fun x hx => (stream_le_intensity G _).trans_lt (h.2.2.2.2.2 x hx)
  match k with
  | 0 => exact h.2.2.2.2.1
  | 1 => exact hs 1 one_pos
  | n+2 =>
    exact (measure_mono Ioc_subset_Ioi_self).trans_lt (hs (1/((n:ℝ)+2)) (by positivity))

abbrev clocks (G : Game) (i : ℕ) :=
  uniform.prod (if i ∈ G.active then G.law i else Measure.dirac 0)
abbrev batches (G : Game) (k : ℕ) := batchLaw (G.ν.restrict (band k))

theorem clocks_prob (h : G.bounded B) (i : ℕ) : IsProbabilityMeasure (G.clocks i) := by
  unfold clocks
  split_ifs with hi
  · have := (h.2.2.1 i hi).1.1
    infer_instance
  · infer_instance

theorem batches_prob (h : G.bounded B) (k : ℕ) : IsProbabilityMeasure (G.batches k) := by
  have := band_finite h k
  unfold batches
  infer_instance

theorem sample_prob (h : G.bounded B) : IsProbabilityMeasure G.sample := by
  have := clocks_prob h
  have := batches_prob h
  change IsProbabilityMeasure ((Measure.infinitePi G.clocks).prod (Measure.infinitePi G.batches))
  infer_instance

theorem label_marginal (h : G.bounded B) (i : ℕ) (hi : i ∈ G.active) :
    MeasurePreserving (fun ω : Sample => ω.1 i) G.sample (uniform.prod (G.law i)) := by
  have := clocks_prob h
  have := batches_prob h
  have hp := (measurePreserving_eval_infinitePi G.clocks i).comp
    (measurePreserving_fst (ν := Measure.infinitePi G.batches))
  rw [show G.clocks i = uniform.prod (G.law i) by simp [clocks,hi]] at hp
  exact hp

theorem mark_marginal (h : G.bounded B) (i : ℕ) (hi : i ∈ G.active) :
    MeasurePreserving (fun ω : Sample => (ω.1 i).2) G.sample (G.law i) := by
  have := (h.2.2.1 i hi).1.1
  exact measurePreserving_snd.comp (label_marginal h i hi)

theorem batch_marginal (h : G.bounded B) (k : ℕ) :
    MeasurePreserving (fun ω : Sample => ω.2 k) G.sample (G.batches k) := by
  have := clocks_prob h
  have := batches_prob h
  exact (measurePreserving_eval_infinitePi G.batches k).comp
    (measurePreserving_snd (μ := Measure.infinitePi G.clocks))


/-- A private slot in the sample arrays. Only the resulting event is
visible to a policy. -/
abbrev Ticket := ℕ ⊕ ℕ × ℕ

def visible (G : Game) (ω : Sample) : Ticket → Prop
  | .inl i => i ∈ G.active
  | .inr (k,j) => j < (ω.2 k).1

def readEvent (ω : Sample) : Ticket → Event
  | .inl i => ((ω.1 i).1,i+1,(ω.1 i).2)
  | .inr (k,j) => (((ω.2 k).2 j).1,0,((ω.2 k).2 j).2)

theorem mem_events {ω : Sample} {e : Event} :
    e ∈ G.events ω ↔ ∃ i, G.visible ω i ∧ readEvent ω i = e := by
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨.inl i,hi,rfl⟩
    · obtain ⟨k,j,hj,rfl⟩ := Set.mem_iUnion.mp hp
      exact ⟨.inr (k,j),hj,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    rcases i with i | ⟨k,j⟩
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨_,Set.mem_iUnion.mpr ⟨k,j,hi,rfl⟩,rfl⟩

theorem measurable_visible (G : Game) (i : Ticket) :
    MeasurableSet {ω | G.visible ω i} := by
  rcases i with i | ⟨k,j⟩
  · exact MeasurableSet.const _
  · exact measurableSet_lt measurable_const (by fun_prop : Measurable (fun ω : Sample => (ω.2 k).1))

theorem measurable_readEvent (i : Ticket) : Measurable (fun ω => readEvent ω i) := by
  rcases i with i | ⟨k,j⟩ <;> simp only [readEvent] <;> fun_prop

def ticketValue (G : Game) (i : Option Ticket) (ω : Sample) : ℝ :=
  match i with
  | none => 0
  | some t => if G.visible ω t then amount (readEvent ω t) else 0

theorem M_eq_iSup (G : Game) (ω : Sample) : G.M ω = ⨆ i, G.ticketValue i ω := by
  change sSup (insert 0 (amount '' G.events ω)) = sSup (range (fun i => G.ticketValue i ω))
  congr 1
  ext x
  constructor
  · rintro (rfl | ⟨e,he,rfl⟩)
    · exact ⟨none,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_events.mp he
      exact ⟨some i,by simp [ticketValue, hi]⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact Or.inl rfl
    | some t =>
      by_cases ht : G.visible ω t
      · exact Or.inr ⟨_,mem_events.mpr ⟨t,ht,rfl⟩,by simp [ticketValue,ht]⟩
      · exact Or.inl (by simp [ticketValue,ht])

theorem measurable_M (G : Game) : Measurable G.M := by
  simp_rw [show G.M = fun ω => ⨆ i, G.ticketValue i ω from funext (G.M_eq_iSup)]
  apply Measurable.iSup
  rintro (_|t)
  · exact measurable_const
  · exact Measurable.ite (G.measurable_visible t) (measurable_readEvent t).snd.snd measurable_const



theorem normalized_ae {ν : Law} {p : ℝ → Prop} (hp : ∀ᵐ x ∂ν, p x) (h0 : p 0) :
    ∀ᵐ x ∂normalize ν, p x := by
  unfold normalize
  split_ifs
  · exact (ae_dirac_eq (a := (0:ℝ))).symm ▸ h0
  · rw [ae_iff, smul_apply, ae_iff.mp hp, smul_zero]

theorem tape_mark_marginal (h : G.bounded B) (k j : ℕ) :
    MeasurePreserving (fun ω : Sample => ((ω.2 k).2 j).2) G.sample
      (normalize (G.ν.restrict (band k))) := by
  have := band_finite h k
  let ν := G.ν.restrict (band k)
  exact measurePreserving_snd.comp ((measurePreserving_eval_infinitePi
    (fun _ : ℕ => uniform.prod (normalize ν)) j).comp
      (measurePreserving_snd.comp (batch_marginal h k)))

/-- Every visible amount inherits an a.e. property of the laws. -/
theorem amounts_ae (h : G.bounded B) {p : ℝ → Prop} (h0 : p 0)
    (hl : ∀ i ∈ G.active, ∀ᵐ x ∂G.law i, p x) (hs : ∀ᵐ x ∂G.ν, p x) :
    ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω, p (amount e) := by
  have all : ∀ᵐ ω ∂G.sample, ∀ t, G.visible ω t → p (amount (readEvent ω t)) := by
    refine ae_all_iff.mpr ?_
    rintro (i | ⟨k,j⟩)
    · by_cases hi : i ∈ G.active
      · exact ((mark_marginal h i hi).quasiMeasurePreserving.ae (hl i hi)).mono
          fun _ hx _ => hx
      · exact Filter.Eventually.of_forall fun _ h' => (hi h').elim
    · exact ((tape_mark_marginal h k j).quasiMeasurePreserving.ae
        (normalized_ae (ae_restrict_of_ae hs) h0)).mono fun _ hx _ => hx
  filter_upwards [all] with ω hω e he
  obtain ⟨t,ht,rfl⟩ := mem_events.mp he
  exact hω t ht

theorem amounts_bounded (h : G.bounded B) :
    ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω, amount e ≤ B :=
  amounts_ae h h.1 (fun i hi => (h.2.2.1 i hi).2) (h.2.2.2.1.mono fun _ hx => hx.2)

theorem M_nonneg (G : Game) (ω : Sample) : 0 ≤ G.M ω := by
  unfold M maximum
  by_cases hb : BddAbove (insert (0 : ℝ) (amount '' G.events ω))
  · exact le_csSup hb (mem_insert _ _)
  · exact le_of_eq (Real.sSup_of_not_bddAbove hb).symm

theorem M_le_of_forall {ω : Sample} {x : ℝ} (hx : 0 ≤ x)
    (he : ∀ e ∈ G.events ω, amount e ≤ x) : G.M ω ≤ x := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨e,he',rfl⟩)
  · exact hx
  · exact he e he'

theorem M_le (h : G.bounded B) : ∀ᵐ ω ∂G.sample, G.M ω ≤ B :=
  (amounts_bounded h).mono fun _ hw => M_le_of_forall h.1 hw

theorem integrable_M (h : G.bounded B) : Integrable G.M G.sample := by
  have := sample_prob h
  refine Integrable.of_bound G.measurable_M.aestronglyMeasurable B ?_
  filter_upwards [M_le h] with ω hω
  rwa [Real.norm_eq_abs, abs_of_nonneg (M_nonneg G ω)]

theorem M_zero_ae (h : G.bounded B) (hν : G.ν = 0)
    (hl : ∀ i ∈ G.active, (G.law i).real (Ioi 0) = 0) :
    ∀ᵐ ω ∂G.sample, G.M ω = 0 := by
  have hao : ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω, amount e ≤ 0 := by
    refine amounts_ae h (p := fun x => x ≤ 0) le_rfl (fun i hi => ?_) (by simp [hν])
    have := (h.2.2.1 i hi).1.1
    rw [ae_iff]
    simpa [not_le, Ioi] using ((measureReal_eq_zero_iff (measure_ne_top (G.law i) (Ioi 0))).mp (hl i hi))
  exact hao.mono fun ω hw => le_antisymm (M_le_of_forall le_rfl hw) (G.M_nonneg ω)



theorem intensity_active_subset (G : Game) {S : Set ℕ} (hS : S ⊆ G.active) :
    {G with active := S}.intensity ≤ G.intensity := by
  refine add_le_add (le_refl G.ν) ?_
  intro s
  rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  apply tsum_le_tsum
  intro i
  by_cases hi : i ∈ S
  · simp [hi,hS hi]
  · simp [hi]

theorem bounded_active_subset (h : G.bounded B) {S : Set ℕ} (hS : S ⊆ G.active) :
    {G with active := S}.bounded B := by
  exact ⟨h.1,h.2.1,fun i hi => h.2.2.1 i (hS hi), h.2.2.2.1,h.2.2.2.2.1,
    fun x hx => (intensity_active_subset G hS _).trans_lt (h.2.2.2.2.2 x hx)⟩

theorem bounded_without (h : G.bounded B) (j : ℕ) : (G.without j).bounded B :=
  bounded_active_subset h (fun _ hi => hi.1)


end Sharp.Game
