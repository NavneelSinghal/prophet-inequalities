module

public import ProphetSecretary.Proofs.Finite.Clocks
import Mathlib.Tactic.Linarith

/-! Probability estimates for the final interval in ps/at.tex, Lemma at:counts. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.PS.Late

def has (G : Game) (x u : ℝ) (w : Sample) : Prop :=
  ∃ e ∈ G.events w, 1-u < e.1 ∧ x < amount e

theorem measurable (G : Game) (x u : ℝ) : MeasurableSet {w | has G x u w} := by
  have he : {w | has G x u w} = ⋃ i : Game.Ticket,
      {w | G.visible w i ∧ 1-u < (Game.readEvent w i).1 ∧ x < amount (Game.readEvent w i)} := by
    ext w
    simp only [mem_ofPred_eq,has,Game.mem_events,mem_iUnion]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,ht,hx⟩
      exact ⟨i,hi,ht,hx⟩
    · rintro ⟨i,hi,ht,hx⟩
      exact ⟨_,⟨i,hi,rfl⟩,ht,hx⟩
  rw [he]
  refine MeasurableSet.iUnion fun i => ?_
  have ht : MeasurableSet {w | 1-u < (Game.readEvent w i).1} :=
    measurableSet_lt measurable_const (Game.measurable_readEvent i).fst
  have hx : MeasurableSet {w | x < amount (Game.readEvent w i)} :=
    measurableSet_lt measurable_const (Game.measurable_readEvent i).snd.snd
  exact (G.measurable_visible i).inter (ht.inter hx)

variable {G : Game} {B x u : ℝ}

theorem count_eq_sum (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0)
    (hx : 0 < x) :
    G.count x = ∑ i ∈ hf.toFinset, (G.law i).real (Ioi x) := by
  rw [Game.count, Measure.real, Game.intensity,hν,zero_add,Measure.sum_apply _ measurableSet_Ioi,
    tsum_eq_sum (s:=hf.toFinset) (fun i hi => by
      rw [ite_eq_right (by simpa using hi : i ∉ G.active)]; simp)]
  rw [ENNReal.toReal_sum (fun i hi => by
    have ha := hf.mem_toFinset.mp hi
    have := (h.2.2.1 i ha).1.1
    rw [ite_eq_left ha]
    exact measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_left (hf.mem_toFinset.mp hi), Measure.restrict_apply measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hx.le)]
  rfl

def region (x u : ℝ) := Ioi (1-u) ×ˢ Ioi x

theorem region_meas (x u : ℝ) : MeasurableSet (region x u) :=
  measurableSet_Ioi.prod measurableSet_Ioi

theorem region_prob (μ : Law) [IsProbabilityMeasure μ] (x : ℝ) (hu : u ∈ Ioo 0 1) :
    (uniform.prod μ).real (region x u) = u * μ.real (Ioi x) := by
  have he : Ioi (1-u) ∩ Ioc 0 1 = Ioc (1-u) 1 :=
    Set.ext fun t => ⟨fun ht => ⟨ht.1,ht.2.2⟩,
      fun ht => ⟨ht.1,(sub_pos.mpr hu.2).trans ht.1,ht.2⟩⟩
  rw [region,measureReal_prod_prod,uniform,measureReal_restrict_apply measurableSet_Ioi,
    he,Real.volume_real_Ioc,sub_sub_cancel,max_eq_left hu.1.le]

theorem has_eq (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0) (x u : ℝ) :
    {w | has G x u w} =ᵐ[G.sample]
      ⋃ i ∈ hf.toFinset, (fun w : Sample => w.1 i) ⁻¹' region x u := by
  filter_upwards [Clocks.empty_stream h hν] with w hw
  simp [has,Game.events,hw,amount,region,and_left_comm]

theorem upper (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0)
    (hx : 0 < x) (hu : u ∈ Ioo 0 1) :
    G.sample.real {w | has G x u w} ≤ u * G.count x := by
  have := Game.sample_prob h
  rw [measureReal_congr (has_eq h hf hν x u), count_eq_sum h hf hν hx, Finset.mul_sum]
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  have ha := hf.mem_toFinset.mp hi
  have := (h.2.2.1 i ha).1.1
  rw [(Game.label_marginal h i ha).measureReal_preimage (region_meas x u).nullMeasurableSet,
    region_prob _ _ hu]

theorem lower (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0)
    (hx : 0 < x) (hu : u ∈ Ioo 0 1) :
    1 - Real.exp (-u * G.count x) ≤ G.sample.real {w | has G x u w} := by
  have := Game.sample_prob h
  have := Game.clocks_prob h
  have := Game.batches_prob h
  have hc : {w | has G x u w}ᶜ =ᵐ[G.sample]
      (↑hf.toFinset : Set ℕ).pi (fun _ => (region x u)ᶜ) ×ˢ (univ : Set (ℕ → Batch)) := by
    filter_upwards [has_eq h hf hν x u] with w hw
    change (¬ has G x u w) ↔ _
    rw [hw]
    simp [Set.mem_pi]
  suffices G.sample.real {w | has G x u w}ᶜ ≤ Real.exp (-u * G.count x) by
    rw [measureReal_compl (measurable G x u),probReal_univ] at this
    linarith
  rw [measureReal_congr hc,count_eq_sum h hf hν hx,Finset.mul_sum,Real.exp_sum]
  change ((Measure.infinitePi G.clocks).prod (Measure.infinitePi G.batches)).real _ ≤ _
  rw [measureReal_prod_prod,probReal_univ,mul_one,Measure.real,
    Measure.infinitePi_pi _ (fun _ _ => (region_meas x u).compl),ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i hi => ?_
  have ha := hf.mem_toFinset.mp hi
  have := (h.2.2.1 i ha).1.1
  change (G.clocks i).real (region x u)ᶜ ≤ _
  rw [Game.clocks,ite_eq_left ha,measureReal_compl (region_meas x u),probReal_univ,
    region_prob _ _ hu,neg_mul,sub_eq_neg_add]
  exact Real.add_one_le_exp _

end Sharp.PS.Late
