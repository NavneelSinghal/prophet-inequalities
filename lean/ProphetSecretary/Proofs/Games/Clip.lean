module

public import ProphetSecretary.Proofs.Finite.Clocks
public import ProphetSecretary.Proofs.Finite.Half
public import Mathlib.Data.Fin.Embedding

/-! Clipping the finite offers, ps/at.tex lines 249–280.
The auxiliary game pays the expected excess when a label is reached. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Sharp.PS.Clip

variable {n : ℕ} {X : Family n}

private theorem sum_step (X : Family n) (S : Finset (Fin n)) :
    (∑ _i ∈ S, bellman X S) = ∑ i ∈ S, ∫ y, max y (bellman X (S.erase i)) ∂X i := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [Finset.sum_const, nsmul_eq_mul, bellman.eq_1 X S,
    mul_div_cancel₀ _ (by exact_mod_cast hs.card_pos.ne' : (S.card:ℝ) ≠ 0),
    Finset.sum_coe_sort S (fun i => ∫ y, max y (bellman X (S.erase i)) ∂X i)]

/-- On extra labels the player can always continue. On common labels
the induction hypothesis compares the two continuation values. -/
theorem bellman_mono (hX : ∀ i, Offer (X i)) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    bellman X S ≤ bellman X T := by
  induction T using Finset.strongInductionOn generalizing S
  case _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · rw [Finset.subset_empty.mp hST]
    have := fun i => (hX i).1
    have hi (i : Fin n) (b : ℝ) : Integrable (fun y => max y b) (X i) :=
      (hX i).2.2.sup (integrable_const b)
    suffices (∑ _i ∈ T, bellman X S) ≤ ∑ _i ∈ T, bellman X T by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at this
      exact le_of_mul_le_mul_left this (by exact_mod_cast ht.card_pos)
    rw [sum_step X T, ← Finset.sum_sdiff hST (f := fun _ => bellman X S),
      ← Finset.sum_sdiff hST (f := fun i => ∫ y, max y (bellman X (T.erase i)) ∂X i),
      sum_step X S]
    apply add_le_add
    · refine Finset.sum_le_sum fun i hi' => ?_
      obtain ⟨hit,his⟩ := Finset.mem_sdiff.mp hi'
      have h := ih _ (Finset.erase_ssubset hit)
        (Finset.subset_erase.mpr ⟨hST,his⟩)
      calc
        _ = ∫ _y, bellman X S ∂X i := by simp
        _ ≤ _ := integral_mono (integrable_const _) (hi i _) (fun _ => h.trans (le_max_right ..))
    · refine Finset.sum_le_sum fun i his => integral_mono (hi i _) (hi i _) fun _ => ?_
      exact max_le_max le_rfl (ih _ (Finset.erase_ssubset (hST his))
        (Finset.erase_subset_erase i hST))

theorem bellman_nonneg (hX : ∀ i, Offer (X i)) (S : Finset (Fin n)) :
    0 ≤ bellman X S := by
  have he : bellman X ∅ = 0 := by rw [bellman]; simp
  exact he ▸ bellman_mono hX (Finset.empty_subset S)

def cap (X : Family n) (i : Fin n) := bellman X (Finset.univ.erase i)
def offers (X : Family n) : Family n :=
  fun i => (X i).map (fun x => min x (cap X i))
def payment (X : Family n) (i : Fin n) := ∫ x, pos (x - cap X i) ∂X i

theorem payment_nonneg (X : Family n) (i : Fin n) : 0 ≤ payment X i :=
  integral_nonneg fun _ => le_max_right ..

theorem cap_le (hX : ∀ i, Offer (X i)) (i : Fin n) : cap X i ≤ secretary X := by
  rw [Finite.secretary_eq X hX]
  exact bellman_mono hX (Finset.erase_subset ..)

theorem one_step (hX : ∀ i, Offer (X i)) (i : Fin n) {w : ℝ} (hw : w ≤ cap X i) :
    (∫ y, max y w ∂X i) = payment X i + ∫ y, max y w ∂offers X i := by
  have := (hX i).1
  have hi : Integrable (fun y => max (min y (cap X i)) w) (X i) :=
    ((hX i).2.2.inf (integrable_const _)).sup (integrable_const _)
  have hm : Measurable (fun x => min x (cap X i)) := measurable_id.inf measurable_const
  have hn : Measurable (fun y => max y w) := measurable_id.sup measurable_const
  rw [offers, integral_map hm.aemeasurable hn.aestronglyMeasurable, payment,
    ← integral_add (Finite.excess_int _ (hX i)) hi]
  apply integral_congr_ae
  filter_upwards with y
  rcases le_total y (cap X i) with h | h
  · rw [pos, max_eq_right (sub_nonpos.mpr h), zero_add, min_eq_left h]
  · rw [pos, max_eq_left (sub_nonneg.mpr h), min_eq_right h,
      max_eq_left hw, max_eq_left (hw.trans h), sub_add_cancel]

def auxiliary (X : Family n) (S : Finset (Fin n)) : ℝ :=
  (∑ i : S, (payment X i + ∫ y, max y (auxiliary X (S.erase i)) ∂offers X i)) / S.card
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.property

theorem auxiliary_eq (hX : ∀ i, Offer (X i)) (S : Finset (Fin n)) :
    auxiliary X S = bellman X S := by
  induction S using Finset.strongInductionOn
  case _ S ih =>
    rw [auxiliary.eq_1 X S, bellman.eq_1 X S]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih _ (Finset.erase_ssubset i.property)]
    exact (one_step hX i (bellman_mono hX
      (Finset.erase_subset_erase i.val (Finset.subset_univ S)))).symm

theorem auxiliary_univ (hX : ∀ i, Offer (X i)) :
    auxiliary X Finset.univ = secretary X := by
  rw [auxiliary_eq hX, Finite.secretary_eq X hX]

theorem realizes (X : Family n) :
    Clocks.Realizes (clipped X) (offers X) Fin.valEmbedding := by
  refine ⟨?_,?_,rfl⟩
  · ext j
    exact ⟨fun hj => ⟨⟨j,hj⟩,rfl⟩, by rintro ⟨i,rfl⟩; exact i.isLt⟩
  · intro i
    simp [clipped, offers, cap]

theorem offer_bounds (hX : ∀ i, Offer (X i)) (i : Fin n) :
    Offer (offers X i) ∧ ∀ᵐ x ∂offers X i, x ≤ cap X i := by
  have hm : Measurable (fun x => min x (cap X i)) := measurable_id.inf measurable_const
  have := (hX i).1
  have hp : IsProbabilityMeasure (offers X i) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (hX i).1
  have hlo : ∀ᵐ x ∂offers X i, 0 ≤ x := by
    apply (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
    filter_upwards [(hX i).2.1] with x hx
    exact le_min hx (bellman_nonneg hX _)
  have hhi : ∀ᵐ x ∂offers X i, x ≤ cap X i :=
    (ae_map_iff hm.aemeasurable measurableSet_Iic).mpr (.of_forall fun _ => min_le_right ..)
  refine ⟨⟨hp,hlo,(integrable_const (cap X i)).mono' measurable_id.aestronglyMeasurable ?_⟩,hhi⟩
  filter_upwards [hlo,hhi] with x hx hu
  simpa only [id, Real.norm_eq_abs, abs_of_nonneg hx] using hu

theorem offer (hX : ∀ i, Offer (X i)) (i : Fin n) : Offer (offers X i) :=
  (offer_bounds hX i).1

theorem running_eq (X : Family n) : (clipped X).J = ∑ i, payment X i := rfl

theorem bounded (hX : ∀ i, Offer (X i)) : (clipped X).bounded (secretary X) := by
  have hB : 0 ≤ secretary X := (Finite.secretary_eq X hX).symm ▸ bellman_nonneg hX _
  have hJ : 0 ≤ (clipped X).J := by
    rw [running_eq]
    exact Finset.sum_nonneg fun i _ => payment_nonneg X i
  have ho (j) (hj : j ∈ (clipped X).active) :
      Offer ((clipped X).law j) ∧ ∀ᵐ x ∂(clipped X).law j, x ≤ secretary X := by
    rw [(realizes X).active] at hj
    obtain ⟨i,rfl⟩ := hj
    rw [(realizes X).law i]
    exact ⟨offer hX i, ((offer_bounds hX i).2).mono fun _ hx => hx.trans (cap_le hX i)⟩
  refine ⟨hB,hJ,ho,by simp [clipped],by simp [clipped],fun x _ => ?_⟩
  rw [Game.intensity,(realizes X).stream,zero_add,Measure.sum_apply _ measurableSet_Ioi]
  have hf : (clipped X).active.Finite := finite_Iio n
  rw [tsum_eq_sum (s := hf.toFinset) (fun j hj => by
    rw [ite_eq_right (by simpa using hj : j ∉ (clipped X).active)]; simp)]
  refine ENNReal.sum_lt_top.mpr fun j hj => ?_
  have hj' : j ∈ (clipped X).active := by simpa using hj
  have := (ho j hj').1.1
  rw [ite_eq_left hj']
  exact measure_lt_top _ _

theorem enlarged (hX : ∀ i, Offer (X i)) : (clipped X).Enlarged :=
  ⟨⟨_,bounded hX⟩, rfl, by simp [clipped]⟩

theorem running_le (hX : ∀ i, Offer (X i)) : (clipped X).J ≤ (clipped X).V := by
  simpa only [(enlarged hX).2.1, add_zero] using Game.wait_le_V (bounded hX)

open Slots

/-- On each realization, the total excess pays for the entire reduction
in the largest offer. -/
theorem maximum_le (X : Family n) (x : Fin n → ℝ) :
    vectorMax x ≤ (∑ i, pos (x i - cap X i)) +
      vectorMax (fun i => min (x i) (cap X i)) := by
  have hp (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ pos (x i - cap X i) := le_max_right ..
  have hm := (vectorMax_le_iff (fun i => min (x i) (cap X i)) _).mp le_rfl
  refine (vectorMax_le_iff ..).mpr ⟨add_nonneg (Finset.sum_nonneg hp) hm.1,fun i => ?_⟩
  refine le_trans ?_ (add_le_add (Finset.single_le_sum hp (Finset.mem_univ i)) (hm.2 i))
  rcases le_total (x i) (cap X i) with h | h
  · rw [pos,max_eq_right (sub_nonpos.mpr h),min_eq_left h,zero_add]
  · rw [pos,max_eq_left (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel]

theorem prophet_le (hX : ∀ i, Offer (X i)) : prophet X ≤ (clipped X).P := by
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (hX i).1
  have : ∀ i, IsProbabilityMeasure (offers X i) := fun i => (offer hX i).1
  let f := fun (i : Fin n) (y : ℝ) => min y (cap X i)
  have mp := measurePreserving_pi X (offers X) (f := f)
    (fun _ => ⟨measurable_id.inf measurable_const,rfl⟩)
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ => pos (x i - cap X i)) (Measure.pi X) :=
    (measurePreserving_eval X i).integrable_comp_of_integrable (Finite.excess_int _ (hX i))
  have he (i : Fin n) : payment X i = ∫ x, pos (x i - cap X i) ∂Measure.pi X := by
    have m := measurePreserving_eval X i
    have hm : Measurable (fun y : ℝ => pos (y - cap X i)) :=
      (measurable_id.sub measurable_const).sup measurable_const
    simpa only [m.map_eq, payment] using
      (integral_map (μ := Measure.pi X) m.measurable.aemeasurable hm.aestronglyMeasurable)
  have ht : Integrable (fun x : Fin n → ℝ => vectorMax (fun i => f i (x i))) (Measure.pi X) :=
    mp.integrable_comp_of_integrable (IID.Finite.top_integrable (offer hX) 0)
  rw [Clocks.prophet_eq (bounded hX) (realizes X) (offer hX), running_eq]
  change prophet X ≤ _ + ∫ x, vectorMax x ∂Measure.pi (offers X)
  simp_rw [he]
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
    measurable_vectorMax.aestronglyMeasurable, ← integral_finsetSum _ (fun i _ => hi i),
    ← integral_add (integrable_finsetSum _ (fun i _ => hi i)) ht]
  exact integral_mono (IID.Finite.top_integrable hX 0)
    ((integrable_finsetSum _ (fun i _ => hi i)).add ht) (maximum_le X)

end Sharp.PS.Clip
