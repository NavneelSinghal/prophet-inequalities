module

public import ProphetSecretary.Proofs.Games.SlotsSuperpose
import Mathlib.Tactic.Linarith

/-! A strict upper bound on rival amounts excludes the entire closed tail.
For each finite set of coordinates, independence gives a product bound.
The omitted label can reduce the exponent's count by at most one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Select
open Game Slots

variable {G : Game} {B x : ℝ} {j : ℕ}

private def labelMass (G : Game) (x : ℝ) (i : ℕ) :=
  (if i ∈ G.active then (G.law i).restrict (Ioi 0) else (0 : Law)) (Ici x)

private def allow (G : Game) (x : ℝ) (j i : ℕ) : Set (ℝ × ℝ) :=
  if i ∈ G.active ∧ i+1 ≠ j then univ ×ˢ Iio x else univ

private theorem label_bound (h : G.bounded B) (hx : 0 < x) (j i : ℕ) :
    (G.clocks i).real (allow G x j i) ≤
      exp ((if i = j-1 then 1 else 0) - (labelMass G x i).toReal) := by
  have := clocks_prob h i
  have he : (0:ℝ) ≤ if i = j-1 then 1 else 0 := by split <;> simp
  by_cases hi : i ∈ G.active
  · have := (h.2.2.1 i hi).1.1
    have hm : (labelMass G x i).toReal = (G.law i).real (Ici x) := by
      rw [labelMass,ite_eq_left hi,Measure.restrict_apply measurableSet_Ici,
        inter_eq_left.mpr (fun _ ha => hx.trans_le ha)]
      rfl
    rw [hm]
    by_cases hj : i+1 = j
    · subst j
      simp only [allow,ne_eq,not_true_eq_false,and_false,ite_false,probReal_univ,
        Nat.add_sub_cancel,ite_true]
      exact one_le_exp (sub_nonneg.mpr (by simp))
    · simp only [allow,hi,hj,ne_eq,not_false_eq_true,and_self,ite_true,clocks,
        measureReal_prod_prod,probReal_univ,one_mul]
      rw [← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ]
      exact le_trans (by linarith only [he]) (add_one_le_exp _)
  · simp only [allow,hi,false_and,ite_false,probReal_univ,labelMass,FunLike.coe_zero,
      Pi.zero_apply,ENNReal.toReal_zero,sub_zero]
    exact one_le_exp he

private theorem finite_bound (h : G.bounded B) (hx : 0 < x) (j : ℕ) (s : Finset ℕ) :
    prob G.sample (fun w => G.rivals j w < x) ≤
      exp (∑ i ∈ s, ((if i = j-1 then 1 else 0) -
        ((G.ν.restrict (band i)).real (Ici x) + (labelMass G x i).toReal))) := by
  have := sample_prob h
  have := clocks_prob h
  have := batches_prob h
  let A := (univ : Set ℝ) ×ˢ Ici x
  have hA : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Ici
  let L := (s : Set ℕ).pi (allow G x j)
  let D := (s : Set ℕ).pi (fun _ => avoid A)
  have he : {w | G.rivals j w < x} ≤ᵐ[G.sample] L ×ˢ D := by
    filter_upwards [amounts_bounded h] with w hw hr
    have hb : BddAbove (insert (0:ℝ)
        (amount '' {e ∈ G.events w | j = 0 ∨ source e ≠ j})) := by
      refine ⟨B,?_⟩
      rintro _ (rfl|⟨e,he,rfl⟩)
      · exact h.1
      · exact hw _ he.1
    have hu (e : Event) (he : e ∈ G.events w) (hj : j = 0 ∨ source e ≠ j) :
        amount e < x := lt_of_le_of_lt (le_csSup hb (Or.inr ⟨e,⟨he,hj⟩,rfl⟩)) hr
    constructor
    · intro i _
      unfold allow
      split_ifs with hi
      · exact ⟨trivial,hu _ (Or.inl ⟨i,hi.1,rfl⟩) (Or.inr hi.2)⟩
      · exact trivial
    · intro k _
      refine disjoint_left.mpr fun p hp ha => ?_
      exact (hu _ (Or.inr ⟨p,mem_iUnion.mpr ⟨k,hp⟩,rfl⟩)
        (or_iff_not_imp_left.mpr fun hj => Ne.symm hj)).not_ge ha.2
  have hl (i : ℕ) : MeasurableSet (allow G x j i) := by
    unfold allow
    split
    · exact MeasurableSet.univ.prod measurableSet_Iio
    · exact MeasurableSet.univ
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans ?_
  change (((Measure.infinitePi G.clocks).prod (Measure.infinitePi G.batches)) (L ×ˢ D)).toReal ≤ _
  rw [Measure.prod_prod,Measure.infinitePi_pi _ (s:=s) (fun i _ => hl i),
    Measure.infinitePi_pi _ (s:=s) (t:=fun _ => avoid A) (fun _ _ => avoid_measurable hA),
    ENNReal.toReal_mul,ENNReal.toReal_prod,ENNReal.toReal_prod,← Finset.prod_mul_distrib,exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    fun i _ => ?_
  have := band_finite h i
  rw [batches,avoid_probability _ hA,ENNReal.toReal_ofReal (exp_pos _).le,
    show (uniform.prod (G.ν.restrict (band i))).real A =
      (G.ν.restrict (band i)).real (Ici x) by rw [measureReal_prod_prod,probReal_univ,one_mul]]
  refine (mul_le_mul_of_nonneg_right (label_bound h hx j i) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← sub_eq_add_neg,sub_right_comm,sub_sub]

theorem void_bound (h : G.bounded B) (_hj : j ∈ G.indices) (hx : 0 < x) :
    prob G.sample (fun w => G.rivals j w < x) ≤ Real.exp (1 - G.intensity.real (Ici x)) := by
  have hm : G.intensity (Ici x) < ⊤ := (measure_mono
    (show Ici x ⊆ Ioi (x/2) from fun _ hy => (half_lt_self hx).trans_le hy)).trans_lt
      (h.2.2.2.2.2 _ (half_pos hx))
  have he : G.intensity (Ici x) =
      (∑' i, (G.ν.restrict (band i)) (Ici x)) + ∑' i, labelMass G x i := by
    rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ici,
      ← Measure.sum_apply (fun i => G.ν.restrict (band i)) measurableSet_Ici,
      ← Measure.restrict_iUnion band_disjoint band_measurable,band_cover,
      Measure.restrict_apply measurableSet_Ici,inter_eq_left.mpr (Ici_subset_Ici.mpr hx.le)]
    rfl
  rw [he] at hm
  obtain ⟨hν,hl⟩ := ENNReal.add_lt_top.mp hm
  have hs : HasSum (fun i =>
      (G.ν.restrict (band i)).real (Ici x) + (labelMass G x i).toReal)
      (G.intensity.real (Ici x)) := by
    rw [measureReal_def,he,ENNReal.toReal_add hν.ne hl.ne,
      ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hν.ne),
      ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hl.ne)]
    exact (ENNReal.hasSum_toReal hν.ne).add (ENNReal.hasSum_toReal hl.ne)
  have ht := (hasSum_ite_eq (j-1) (1:ℝ)).sub hs
  exact ge_of_tendsto (continuous_exp.continuousAt.tendsto.comp ht)
    (.of_forall (finite_bound h hx j))

end Sharp.PS.Select
