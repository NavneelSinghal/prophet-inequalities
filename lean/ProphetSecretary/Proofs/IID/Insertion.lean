module

public import ProphetSecretary.Proofs.IID.Batch
public import ProphetSecretary.Companion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Ranked

open Cloud

scoped instance clocks_prob (td : Option ℝ) : IsProbabilityMeasure (clocks td) := by
  cases td <;> simp only [clocks, Option.elim] <;> infer_instance
scoped instance finite_ranks (I : Ranked) : IsFiniteMeasure I.ranks := by
  unfold ranks
  infer_instance
scoped instance draws_prob (I : Ranked) (td : Option ℝ) : IsProbabilityMeasure (I.draws td) := by
  unfold draws
  infer_instance

abbrev Experiment := ℝ × ℝ × Batch
def point (e : Event) : Point := (e.1, amount e)
def ordinary (p : Point) : Event := (p.1,0,p.2)
def hit (I : Ranked) (r : Policy) (z : Experiment) (p : Point) : Prop :=
  I.select r z.1 z.2.1 (insert p (cloud z.2.2)) = ordinary p
def raw (I : Ranked) (r : Policy) (td : Option ℝ) (p : Point) :=
  I.draws td {z | I.hit r z p}

def density (I : Ranked) (r : Policy) (td : Option ℝ) (p : Point) :=
  if p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo 0 I.rate ∧ td ≠ some p.1 then I.raw r td p else 0

def selected (I : Ranked) (r : Policy) (A : Set Point) : Set Experiment :=
  {z | inside A (I.chosen r z)}

theorem with_background {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (ρ : Measure Point)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (g : α × β → ℝ≥0∞) (f : α × β → Point → ℝ≥0∞)
    (hg : Measurable g) (hf : Measurable (Function.uncurry f))
    (h : ∀ a, (∫⁻ b, g (a,b) ∂ν) = ∫⁻ p, ∫⁻ b, f (a,b) p ∂ν ∂ρ) :
    (∫⁻ z, g z ∂μ.prod ν) = ∫⁻ p, ∫⁻ z, f z p ∂μ.prod ν ∂ρ := by
  rw [lintegral_prod _ hg.aemeasurable]
  simp_rw [h]
  rw [lintegral_lintegral_swap (f:=fun a p => ∫⁻ b, f (a,b) p ∂ν)]
  · exact lintegral_congr_ae (.of_forall fun p =>
      (lintegral_prod (fun z => f z p)
        (hf.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm)
  · apply Measurable.aemeasurable
    exact Measurable.lintegral_prod_right (f:=fun (ap : α × Point) b => f (ap.1,b) ap.2)
      (hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))

variable {I : Ranked} {r : Policy} {A : Set Point}

theorem measurable_point : Measurable point :=
  measurable_fst.prodMk measurable_snd.snd

theorem measurable_inside (hA : MeasurableSet A) :
    MeasurableSet {e | inside A e} :=
  (measurableSet_singleton expiry).compl.inter
    ((measurable_fst (measurableSet_singleton 0) |> fun h => measurable_snd h).inter
      (measurable_point hA))

theorem measurable_selected (hr : I.legal r) (hA : MeasurableSet A) :
    MeasurableSet (I.selected r A) :=
  hr.1 (measurable_inside hA)

theorem measurable_hit (hr : I.legal r) :
    MeasurableSet {z : Experiment × Point | I.hit r z.1 z.2} :=
  measurableSet_eq_fun hr.2
    (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd))

theorem chosen_mem (I : Ranked) (r : Policy) (z : Experiment) (h : I.chosen r z ≠ expiry) :
    I.chosen r z ∈ I.points z.1 (cloud z.2.2) := by
  unfold chosen select first at *
  split_ifs at * with he
  · exact he.exists.choose_spec.1.1
  · contradiction

theorem inside_exists (I : Ranked) (r : Policy) (z : Experiment) (h : inside A (I.chosen r z)) :
    ∃ i ∈ Finset.range z.2.2.1, I.chosen r z = ordinary (z.2.2.2 i) := by
  rcases chosen_mem I r z h.1 with h' | ⟨p,⟨i,hi,rfl⟩,he⟩
  · have hs := h.2.1
    rw [h'] at hs
    contradiction
  · exact ⟨i, Finset.mem_range.mpr hi, he.symm⟩


def trial (A : Set Point) (e : Event) (p : Point) : ℝ≥0∞ :=
  if p ∈ A ∧ e = ordinary p then 1 else 0

theorem measurable_trial (hA : MeasurableSet A) :
    Measurable (fun z : Event × Point => trial A z.1 z.2) :=
  Measurable.ite ((measurable_snd hA).inter <| measurableSet_eq_fun measurable_fst
    (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd)))
    measurable_const measurable_const

theorem trial_sum (I : Ranked) (r : Policy) (z : Experiment)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (hz : Function.Injective z.2.2.2) :
    (I.selected r A).indicator (1 : Experiment → ℝ≥0∞) z =
    ∑ i ∈ Finset.range z.2.2.1, trial A (I.chosen r z) (z.2.2.2 i) := by
  by_cases h : z ∈ I.selected r A
  · obtain ⟨i,hi,he⟩ := inside_exists I r z (A:=A) h
    have hm : point (I.chosen r z) ∈ A := h.2.2
    rw [he] at hm
    rw [indicator_of_mem h, Finset.sum_eq_single_of_mem i hi]
    · exact (ite_eq_left (show z.2.2.2 i ∈ A ∧ I.chosen r z = ordinary (z.2.2.2 i) from
        ⟨hm,he⟩)).symm
    · intro j _ hj
      unfold trial
      apply ite_eq_right
      exact fun h' => hj (hz (congrArg point (h'.2.symm.trans he)))
  · rw [indicator_of_notMem h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    unfold trial
    apply ite_eq_right
    rintro ⟨hi,he⟩
    apply h
    change inside A (I.chosen r z)
    rw [he]
    refine ⟨?_,rfl,hi⟩
    intro hn
    have ht : (z.2.2.2 i).1 = 2 := congrArg Prod.fst hn
    exact (by norm_num : ¬ (2:ℝ) ≤ 1) (ht ▸ (ha hi).1.2)

theorem conditional_trial (hr : I.legal r) (hA : MeasurableSet A)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (t u : ℝ) :
    (∫⁻ b, (I.selected r A).indicator 1 (t,u,b) ∂batchLaw I.ranks) =
    ∫⁻ p, ∫⁻ b, trial A (I.select r t u (insert p (cloud b))) p
      ∂batchLaw I.ranks ∂uniform.prod I.ranks := by
  let f := fun E p => trial A (I.select r t u E) p
  have hf : Measurable fun z : Batch × Point => f (cloud z.1) z.2 :=
    (measurable_trial hA).comp ((hr.1.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)
  have hi : Measurable fun z : Batch × Point => f (insert z.2 (cloud z.1)) z.2 :=
    (measurable_trial hA).comp ((hr.2.comp
      ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)).prodMk measurable_snd)
  refine Eq.trans ?_ (mecke I.ranks f hf hi)
  exact lintegral_congr_ae ((batch_injective I.ranks).mono
    fun b hb => trial_sum I r (t,u,b) ha hb)

def inserted (I : Ranked) (r : Policy) (A : Set Point) (z : Experiment) (p : Point) :=
  trial A (I.select r z.1 z.2.1 (insert p (cloud z.2.2))) p

theorem measurable_inserted (hr : I.legal r) (hA : MeasurableSet A) :
    Measurable (Function.uncurry (I.inserted r A)) :=
  (measurable_trial hA).comp (hr.2.prodMk measurable_snd)

theorem selected_raw (hr : I.legal r) (hA : MeasurableSet A)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (td : Option ℝ) :
    I.draws td (I.selected r A) = ∫⁻ p in A, I.raw r td p ∂uniform.prod I.ranks := by
  rw [← lintegral_indicator_one (measurable_selected hr hA)]
  have hg : Measurable ((I.selected r A).indicator (1 : Experiment → ℝ≥0∞)) :=
    measurable_const.indicator (measurable_selected hr hA)
  have hf := measurable_inserted hr hA
  rw [draws, with_background (clocks td) (uniform.prod (batchLaw I.ranks)) (uniform.prod I.ranks)
    ((I.selected r A).indicator 1) (I.inserted r A) hg hf]
  · rw [← lintegral_indicator hA]
    apply lintegral_congr_ae
    filter_upwards with p
    have hh : MeasurableSet {z | I.hit r z p} :=
      (measurable_id.prodMk measurable_const) (measurable_hit hr)
    by_cases h : p ∈ A
    · rw [indicator_of_mem h, raw, ← lintegral_indicator_one hh]
      simp [inserted, trial, h, Set.indicator, hit, draws]
      apply lintegral_congr_ae
      filter_upwards with z
      split_ifs with hh' <;> simp [hh']
    · simp [inserted, trial, h]
  · intro t
    refine with_background uniform (batchLaw I.ranks) (uniform.prod I.ranks)
      (fun z => (I.selected r A).indicator 1 (t,z))
      (fun z => I.inserted r A (t,z)) (hg.comp (measurable_const.prodMk measurable_id))
      (hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) ?_
    exact conditional_trial hr hA ha t


theorem measurable_raw (hr : I.legal r) (td : Option ℝ) : Measurable (I.raw r td) := by
  let f := fun z p => if I.hit r z p then (1:ℝ≥0∞) else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (measurable_hit hr) measurable_const measurable_const
  have he : I.raw r td = (fun p => ∫⁻ z, f z p ∂I.draws td) := by
    funext p
    have hh : MeasurableSet {z | I.hit r z p} :=
      (measurable_id.prodMk measurable_const) (measurable_hit hr)
    rw [raw, ← lintegral_indicator_one hh]
    rfl
  rw [he]
  exact Measurable.lintegral_prod_left hf

theorem measurable_density (hr : I.legal r) (td : Option ℝ) :
    Measurable (I.density r td) := by
  have ht : MeasurableSet {p : Point | td ≠ some p.1} := by
    cases td with
    | none => simp
    | some t =>
      simp only [ne_eq, Option.some.injEq]
      exact (measurableSet_eq_fun measurable_const measurable_fst).compl
  exact Measurable.ite (((measurableSet_Ioo.prod measurableSet_Ioo).inter ht))
    (measurable_raw hr td) measurable_const

theorem density_le (I : Ranked) (r : Policy) (td : Option ℝ) (p : Point) :
    I.density r td p ≤ 1 := by
  unfold density raw
  split_ifs
  · exact prob_le_one
  · exact zero_le

theorem density_real (I : Ranked) (r : Policy) (td : Option ℝ) (p : Point) :
    (I.density r td p).toReal = I.acceptProb r td p := by
  unfold density acceptProb raw prob hit ordinary Measure.real
  split_ifs <;> simp

theorem measurable_accept (hr : I.legal r) (td : Option ℝ) :
    Measurable (I.acceptProb r td) := by
  rw [← funext (density_real I r td)]
  exact (measurable_density hr td).ennreal_toReal

theorem clock_ae (td : Option ℝ) :
    ∀ᵐ p : Point ∂volume, td ≠ some p.1 := by
  cases td with
  | none => simp
  | some t =>
    simp only [ne_eq, Option.some.injEq]
    apply (Measure.ae_prod_iff_ae_ae
      (μ:=(volume : Law)) (ν:=(volume : Law))
      (measurableSet_eq_fun (measurable_const (a:=t)) measurable_fst).compl).mpr
    have ht : ∀ᵐ x : ℝ ∂volume, t ≠ x := by simp [ae_iff]
    filter_upwards [ht] with x hx
    exact .of_forall fun _ => hx

theorem selected_density (hr : I.legal r) (hA : MeasurableSet A)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (td : Option ℝ) :
    I.draws td (I.selected r A) = ∫⁻ p in A, I.density r td p := by
  have he : uniform.prod I.ranks =
      (volume : Measure Point).restrict (Ioo (0:ℝ) 1 ×ˢ Ioo 0 I.rate) := by
    unfold uniform ranks
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.prod_restrict]
    rfl
  rw [selected_raw hr hA ha, he, Measure.restrict_restrict hA, inter_comm,
    ← setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (clock_ae td)] with p hp
  simp [Set.indicator, density, hp]


/-- The selected ordinary point has density equal to its insertion probability.
Using the measure identity lets us integrate unbounded rewards as well. -/
theorem selected_map (hr : I.legal r) (hA : MeasurableSet A)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (td : Option ℝ) :
    ((I.draws td).restrict (I.selected r A)).map (point ∘ I.chosen r) =
      (volume.restrict A).withDensity (I.density r td) := by
  ext B hB
  have hm := measurable_point.comp hr.1
  have he : (point ∘ I.chosen r) ⁻¹' B ∩ I.selected r A = I.selected r (B ∩ A) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, Function.comp_apply, selected, mem_ofPred_eq,
      inside, point]
    tauto
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), he,
    selected_density hr (hB.inter hA) (inter_subset_right.trans ha) td,
    withDensity_apply _ hB, Measure.restrict_restrict hB]

theorem selected_integral (hr : I.legal r) (hA : MeasurableSet A)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (td : Option ℝ)
    (g : Point → ℝ) (hg : Measurable g) :
    (∫ z in I.selected r A, g (point (I.chosen r z)) ∂I.draws td) =
    ∫ p in A, g p * I.acceptProb r td p := by
  change (∫ z in I.selected r A, g ((point ∘ I.chosen r) z) ∂I.draws td) = _
  rw [← integral_map (measurable_point.comp hr.1).aemeasurable hg.aestronglyMeasurable,
    selected_map hr hA ha td, integral_withDensity_eq_integral_toReal_smul (measurable_density hr td)
      (.of_forall fun p => lt_of_le_of_lt (density_le I r td p) ENNReal.one_lt_top)]
  simp only [smul_eq_mul, density_real, mul_comm]

theorem insertion_prob (hr : I.legal r) (hA : MeasurableSet A)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (td : Option ℝ) :
    prob (I.draws td) (fun z => inside A (I.chosen r z)) =
      (∫ p in A, I.acceptProb r td p) := by
  simpa [prob, selected] using selected_integral hr hA ha td (fun _ => 1) measurable_const

theorem insertion_reward (hr : I.legal r) (hA : MeasurableSet A)
    (ha : A ⊆ Icc (0:ℝ) 1 ×ˢ Icc 0 I.rate) (td : Option ℝ) :
    (∫ z, if inside A (I.chosen r z) then I.x (amount (I.chosen r z)) else 0 ∂I.draws td) =
      ∫ p in A, I.x p.2 * I.acceptProb r td p := by
  rw [← selected_integral hr hA ha td (fun p => I.x p.2) (I.measurable.comp measurable_snd),
    ← integral_indicator (measurable_selected hr hA)]
  rfl

end Sharp.IID.Ranked

