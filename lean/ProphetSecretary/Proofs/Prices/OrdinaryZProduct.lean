module

import all ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.PercentileWaitLaw

/-! Conditional on the clocks, the observations before t are all zero
with probability equal to the product of their atom masses times the
stream void probability. We refresh one mark at a time, keeping any
function of the pending set unchanged. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.OrdinaryZ
open PS Game Flow
variable {G : Game} {B t : ℝ} {S : Finset ℕ} {i : ℕ} {g : Sample → ℝ}

private def rate (G : Game) (t : ℝ) (i : ℕ) (w : Sample) :=
  if t < (w.1 i).1 then 1 else (G.law i).real {0}

private def good (t : ℝ) (S : Finset ℕ) : Set Sample :=
  {w | ∀ i ∈ S, w.1 i ∉ First.early t}

private theorem good_meas (t : ℝ) (S : Finset ℕ) : MeasurableSet (good t S) :=
  measurableSet_setOfPred.mpr (Measurable.forall fun i => Measurable.imp measurable_const
    (measurableSet_setOfPred.mp (show MeasurableSet {w : Sample | w.1 i ∉ First.early t} from
      (show Measurable (fun w : Sample => w.1 i) by fun_prop) (First.early_meas t).compl)))

private theorem rate_int (t : ℝ) (i : ℕ) (hg : Integrable g G.sample) :
    Integrable (fun w => rate G t i w * g w) G.sample := by
  have hm : Measurable (rate G t i) :=
    Measurable.ite (measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp measurable_fst).fst) measurable_const measurable_const
  refine hg.bdd_mul hm.aestronglyMeasurable (c := max 1 ‖(G.law i).real {0}‖) ?_
  filter_upwards with w
  unfold rate
  split
  · rw [norm_one]; exact le_max_left _ _
  · exact le_max_right _ _

private theorem prod_int (t : ℝ) (S : Finset ℕ) (hg : Integrable g G.sample) :
    Integrable (fun w => (∏ i ∈ S, rate G t i w) * g w) G.sample := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i A hi ih =>
    simp_rw [Finset.prod_insert hi,mul_assoc]
    exact rate_int t i ih

private def fixed (i : ℕ) (g : Sample → ℝ) : Prop :=
  ∀ (w : Sample) (u y : ℝ), g (refresh i (u,y) w) = g (refresh i (u,0) w)

private theorem fresh (h : G.bounded B) (hi : i ∈ G.active) (hg : Integrable g G.sample) :
    (∫ w, g w ∂G.sample) =
      ∫ w, ∫ u, ∫ y, g (refresh i (u,y) w) ∂G.law i ∂uniform ∂G.sample := by
  have := sample_prob h
  have := (h.2.2.1 i hi).1.1
  have hp := refresh_map h i
  rw [clocks,ite_eq_left hi] at hp
  have hint := hp.integrable_comp_of_integrable hg
  nth_rw 1 [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hg.aestronglyMeasurable)]
  refine (integral_prod_symm (g ∘ fun z => refresh i z.1 z.2) hint).trans ?_
  exact integral_congr_ae (hint.prod_left_ae.mono fun w hw =>
    integral_prod (fun p => g (refresh i p w)) hw)

private theorem one (h : G.bounded B) (hi : i ∈ G.active) (t : ℝ)
    (hg : Integrable g G.sample) (hf : fixed i g) :
    (∫ w, if w.1 i ∉ First.early t then g w else 0 ∂G.sample) =
      ∫ w, rate G t i w * g w ∂G.sample := by
  have ho := (h.2.2.1 i hi).1
  have := ho.1
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have he : MeasurableSet {w : Sample | w.1 i ∉ First.early t} :=
    (show Measurable (fun w : Sample => w.1 i) by fun_prop) (First.early_meas t).compl
  have hu : Integrable (fun w => if w.1 i ∉ First.early t then g w else 0) G.sample :=
    (hg.indicator he).congr (.of_forall fun w => by
      by_cases hw : w.1 i ∈ First.early t <;> simp [indicator,hw])
  rw [fresh h hi hu,fresh h hi (rate_int t i hg)]
  refine integral_congr_ae (.of_forall fun w => integral_congr_ae ?_)
  filter_upwards [uniform.ae_ne t] with u hu
  simp only [hf w]
  simp only [rate,refresh,Function.update_self]
  rcases hu.lt_or_gt with hl|hl
  · rw [ite_eq_right hl.not_gt,integral_const,probReal_univ,one_smul]
    have hz : (∫ y, ({0} : Set ℝ).indicator (fun _ => g (refresh i (u,0) w)) y ∂G.law i) =
        (G.law i).real {0} * g (refresh i (u,0) w) := by
      rw [integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul]
    refine Eq.trans ?_ hz
    apply integral_congr_ae
    filter_upwards [ho.2.1] with y hy
    rcases hy.eq_or_lt with he|he
    · subst y; simp [First.early,refresh]
    · simp [First.early,hl,he,he.ne']
  · simp [First.early,hl,hl.not_gt]

private theorem labels (h : G.bounded B) (hs : (S : Set ℕ) ⊆ G.active) (t : ℝ)
    (hg : Integrable g G.sample) (hf : ∀ i ∈ S, fixed i g) :
    (∫ w, (good t S).indicator g w ∂G.sample) =
      ∫ w, (∏ i ∈ S, rate G t i w) * g w ∂G.sample := by
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have he : good t ∅ = univ := by ext; simp [good]
    simp [he]
  | @insert i A hi ih =>
    have hh := hf i (Finset.mem_insert_self _ _)
    have hc : fixed i ((good t A).indicator g) := by
      intro w u y
      have he : refresh i (u,y) w ∈ good t A ↔ refresh i (u,0) w ∈ good t A := by
        unfold good
        simp only [mem_ofPred_eq,refresh]
        exact forall_congr' fun j => forall_congr' fun hj => by
          have hne : j ≠ i := fun hji => hi (hji ▸ hj)
          simp [hne]
      simp only [Set.indicator,he,hh w u y]
    have He : (good t (insert i A)).indicator g =
        fun w => if w.1 i ∉ First.early t then (good t A).indicator g w else 0 := by
      ext w
      simp only [Set.indicator,good,mem_ofPred_eq,Finset.forall_mem_insert]
      by_cases hw : w.1 i ∈ First.early t
      · simp [hw]
      · simp only [hw,not_false_eq_true,true_and,ite_true]
        congr 1
    have hr : ∀ j ∈ A, fixed j (fun w => rate G t i w * g w) := by
      intro j hj w u y
      have hne : i ≠ j := by rintro rfl; contradiction
      dsimp only
      rw [hf j (Finset.mem_insert_of_mem hj) w u y]
      simp only [rate,refresh,Function.update_of_ne hne]
    rw [He,one h (hs (Finset.mem_insert_self _ _)) t (hg.indicator (good_meas t A)) hc]
    refine Eq.trans ?_ ((ih (fun _ h => hs (Finset.mem_insert_of_mem h))
      (rate_int t i hg) hr).trans ?_)
    · exact integral_congr_ae (.of_forall fun w => by
        by_cases hw : w ∈ good t A <;> simp [indicator,hw])
    · exact integral_congr_ae (.of_forall fun w => by
        dsimp only
        rw [Finset.prod_insert hi,mul_left_comm,mul_assoc])

private def clean (t : ℝ) :=
  univ.pi (fun _ : ℕ => Slots.avoid (First.early t))

private theorem clean_meas (t : ℝ) : MeasurableSet (clean t) :=
  .univ_pi fun _ => Slots.avoid_measurable (First.early_meas t)

private theorem separate (hS : G.active = (S:Set ℕ)) (t : ℝ) (w : Sample) :
    w ∈ First.reach G t ↔ w ∈ good t S ∧ w.2 ∈ clean t := by
  rw [First.reach_eq]
  simp only [mem_prod,Set.mem_pi,mem_univ,forall_const,good,mem_ofPred_eq,clean]
  refine and_congr_left fun _ => ⟨?_,?_⟩
  · intro h i hi
    simpa [First.safe,hS,hi] using h i
  · intro h i
    by_cases hi : i ∈ S
    · simpa [First.safe,hS,hi] using h i hi
    · simp [First.safe,hS,hi]

private theorem split_stream (h : regular G B) (ht : t ∈ Ioo (0:ℝ) 1)
    (hg : Integrable g G.sample) (hc : ∀ (u : ℕ → ℝ × ℝ) x y, g (u,x) = g (u,y)) :
    (∫ w, (Prod.snd ⁻¹' clean t).indicator g w ∂G.sample) =
      ∫ w, exp (-(t * G.ν.real univ)) * g w ∂G.sample := by
  have := clocks_prob h.1
  have := batches_prob h.1
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  let C := Measure.infinitePi G.clocks
  let D := Measure.infinitePi G.batches
  have hf : Integrable g (C.prod D) := hg
  have he : D.real (clean t) = exp (-(t * G.ν.real univ)) := by
    have hh : G.ν (Ioi 0) = G.ν univ :=
      measure_congr (h.2.2.2.2.mono fun _ hy => ⟨fun _ => trivial,fun _ => hy.1⟩)
    simpa only [Measure.real,hh,D,clean] using First.stream_prob G (Ioo_subset_Icc_self ht)
  let A : Set Sample := Prod.snd ⁻¹' clean t
  have hm : MeasurableSet A := measurable_snd (clean_meas t)
  rw [integral_const_mul,← he]
  change (∫ w, A.indicator g w ∂C.prod D) = _ * (∫ w, g w ∂C.prod D)
  rw [integral_prod _ (hf.indicator hm),integral_prod _ hf,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  let y : ℕ → Batch := fun _ => (0, fun _ => (0,0))
  change (∫ x, (clean t).indicator (fun z => g (u,z)) x ∂D) =
    D.real (clean t) * (∫ x, g (u,x) ∂D)
  have he' : (fun x => g (u,x)) = (fun _ => g (u,y)) := funext fun x => hc _ x y
  rw [he',integral_indicator_const _ (clean_meas t),integral_const,probReal_univ,one_smul,
    smul_eq_mul]

theorem reach_pending (h : regular G B) (hS : G.active = (S:Set ℕ))
    (ht : t ∈ Ioo (0:ℝ) 1) (f : Set ℕ → ℝ) :
    (∫ w, if w ∈ First.reach G t then f (G.pending w t) else 0 ∂G.sample) =
    (∫ w, exp (-(t * G.ν.real univ)) *
      (∏ i ∈ S, if t < (w.1 i).1 then 1 else (G.law i).real {0}) *
      f (G.pending w t) ∂G.sample) := by
  let g (w : Sample) := f (G.pending w t)
  have hg : Integrable g G.sample := by
    unfold g Game.pending
    rw [hS]
    simpa only [sub_sub_cancel] using Percentile.pending_integrable h.1 S (1-t) f
  let A : Set Sample := Prod.snd ⁻¹' clean t
  have hm : MeasurableSet A := measurable_snd (clean_meas t)
  have hx : ∀ i ∈ S, fixed i (A.indicator g) := by
    intro i _ w u y
    have he : G.pending (refresh i (u,y) w) t = G.pending (refresh i (u,0) w) t := by
      ext j
      by_cases hj : j = i <;> simp [Game.pending,refresh,hj]
    simp only [indicator,g,he]
    rfl
  refine Eq.trans ?_ ((labels h.1 hS.symm.subset t (hg.indicator hm) hx).trans ?_)
  · apply integral_congr_ae
    refine .of_forall fun w => ?_
    by_cases hw : w ∈ good t S <;> simp [separate hS,indicator,hw,A,g]
  · have hh := split_stream h ht (prod_int t S hg) (by intros; rfl)
    refine Eq.trans ?_ (hh.trans ?_)
    · exact integral_congr_ae (.of_forall fun w => by
        by_cases hw : w.2 ∈ clean t <;> simp [A,indicator,hw])
    · exact integral_congr_ae (.of_forall fun w => by simp [mul_assoc,rate,g])

end Sharp.Prices.OrdinaryZ
