module

public import ProphetSecretary.Proofs.Games.Next
import Mathlib.Tactic.Linarith

/-! Conditional on all active labels arriving after t, their independent
uniform clocks are rescaled to (t,1]. The marks are unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B t : ℝ}

theorem later_meas (t : ℝ) : Measurable (later t) := by unfold later; fun_prop

theorem afterLabels_meas (G : Game) (t : ℝ) : MeasurableSet (afterLabels G t) := by
  unfold afterLabels
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_pi_apply i).fst

theorem shifted_meas (G : Game) (t : ℝ) : Measurable (shifted G t) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ G.active
  · simp only [shifted,hi,ite_true]
    exact (later_meas t).comp (measurable_pi_apply i)
  · simp only [shifted,hi,ite_false]
    exact measurable_pi_apply i

theorem uniform_later (ht : t ∈ Ico 0 1) :
    uniform.restrict (Ioi t) =
      ENNReal.ofReal (1-t) • uniform.map (fun x => t+(1-t)*x) := by
  have hp := sub_pos.mpr ht.2
  let f := fun x => t+(1-t)*x
  have hm : Measurable f := by unfold f; fun_prop
  have he : ENNReal.ofReal (1-t) • (volume : Law).map f = volume := by
    have ha := congrArg (fun μ : Law => μ.map (t + ·)) (Real.smul_map_volume_mul_left hp.ne')
    rw [abs_of_pos hp,Measure.map_smul _ (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_add_left (volume : Law) t).map_eq] at ha
    exact ha
  have hpre : f ⁻¹' Ioc t 1 = Ioc 0 1 := by
    ext x
    change (t < t+(1-t)*x ∧ t+(1-t)*x ≤ 1) ↔ 0 < x ∧ x ≤ 1
    rw [lt_add_iff_pos_right,mul_pos_iff_of_pos_left hp,← le_sub_iff_add_le',
      mul_le_iff_le_one_right hp]
  have hinter : Ioi t ∩ Ioc 0 1 = Ioc t 1 := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans_lt h.1,h.2⟩⟩
  have hh := congrArg (fun μ : Law => μ.restrict (Ioc t 1)) he.symm
  rw [Measure.restrict_smul,Measure.restrict_map hm measurableSet_Ioc,hpre] at hh
  rw [uniform,Measure.restrict_restrict measurableSet_Ioi,hinter]
  exact hh

theorem later_map (μ : Law) [IsProbabilityMeasure μ] {t : ℝ} (ht : t ∈ Ico 0 1) :
    (uniform.prod μ).restrict (Ioi t ×ˢ univ) =
      ENNReal.ofReal (1-t) • (uniform.prod μ).map (later t) := by
  have hm : Measurable (fun x : ℝ => t+(1-t)*x) := by fun_prop
  rw [← Measure.prod_restrict,Measure.restrict_univ,uniform_later ht,Measure.prod_smul_left]
  congr 1
  exact (by rw [Measure.map_id] : (uniform.map (fun x => t+(1-t)*x)).prod μ =
    (uniform.map (fun x => t+(1-t)*x)).prod (μ.map id)).trans
    (Measure.map_prod_map uniform μ hm measurable_id)

/-- The probability of seeing no label up to t factors over active labels.
Inactive coordinates are left untouched. -/
theorem labels_map (h : G.bounded B) (hf : G.active.Finite) (ht : t ∈ Ico 0 1) :
    (Measure.infinitePi G.clocks).restrict (afterLabels G t) =
      (ENNReal.ofReal (1-t)) ^ G.active.ncard • (Measure.infinitePi G.clocks).map (shifted G t) := by
  have := clocks_prob h
  let f (i : ℕ) (x : ℝ × ℝ) := if i ∈ G.active then later t x else x
  let S (i : ℕ) : Set (ℝ × ℝ) := if i ∈ G.active then Ioi t ×ˢ univ else univ
  let c (i : ℕ) := if i ∈ G.active then ENNReal.ofReal (1-t) else 1
  let C := (ENNReal.ofReal (1-t)) ^ G.active.ncard
  have hC : C ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.2)).ne'
  have hfin : C ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hm (i : ℕ) : Measurable (f i) := by
    by_cases hi : i ∈ G.active
    · simpa only [f,hi,ite_true] using later_meas t
    · simp only [f,hi,ite_false]
      exact measurable_id
  have hs (i : ℕ) : MeasurableSet (S i) := by
    unfold S
    split
    · exact measurableSet_Ioi.prod .univ
    · exact .univ
  have hc (i : ℕ) : c i ≤ 1 := by
    unfold c
    split
    · exact ENNReal.ofReal_le_one.mpr (sub_le_self _ ht.1)
    · exact le_rfl
  have hprod : ∏' i, c i = C := by
    rw [tprod_eq_prod (s:=hf.toFinset) (fun i hi => by
      simp [c,show i ∉ G.active by simpa using hi]),
      Finset.prod_congr (s₂:=hf.toFinset) (g:=fun _ => ENNReal.ofReal (1-t)) rfl
        (fun i hi => ite_eq_left (by simpa using hi : i ∈ G.active)),
      Finset.prod_const,← Set.ncard_eq_toFinset_card G.active hf]
  let ρ := fun i => (G.clocks i).map (f i)
  have hp (i : ℕ) : IsProbabilityMeasure (ρ i) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr (clocks_prob h i)
  have he (i : ℕ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      G.clocks i (A ∩ S i) = c i * ρ i A := by
    by_cases hi : i ∈ G.active
    · have := (h.2.2.1 i hi).1.1
      rw [← Measure.restrict_apply hA]
      simp only [S,c,ρ,f,clocks,hi,ite_true,later_map _ ht,smul_apply,smul_eq_mul]
    · simp [S,c,ρ,f,hi,show (fun x : ℝ × ℝ => x) = id by rfl]
  have hnorm : C⁻¹ • (Measure.infinitePi G.clocks).restrict (afterLabels G t) =
      Measure.infinitePi ρ := by
    apply Measure.eq_infinitePi
    intro s A hA
    let T (i : ℕ) := if i ∈ s then A i else univ
    have hT (i : ℕ) : MeasurableSet (T i) := by
      unfold T
      split
      · exact hA _
      · exact .univ
    have hpre : (s : Set ℕ).pi A ∩ afterLabels G t = univ.pi (fun i => T i ∩ S i) := by
      ext w
      simp only [mem_inter_iff,Set.mem_pi,Finset.mem_coe,mem_univ,forall_const]
      constructor
      · rintro ⟨hw,ha⟩ i
        constructor
        · by_cases hi : i ∈ s <;> simp [T,hi,hw]
        · by_cases hi : i ∈ G.active
          · simp [S,hi,ha i hi]
          · simp [S,hi]
      · intro hw
        exact ⟨fun i hi => by simpa [T,hi] using (hw i).1,
          fun i hi => by simpa [S,hi] using (hw i).2⟩
    have hTprod : (∏' i, ρ i (T i)) = ∏ i ∈ s, ρ i (A i) := by
      rw [tprod_eq_prod (s:=s) (fun i hi => by simp [T,hi])]
      exact Finset.prod_congr rfl fun i hi => by simp [T,hi]
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply
      (.pi s.countable_toSet fun i _ => hA i),hpre,
      Measure.infinitePi_pi_univ _ (fun i => (hT i).inter (hs i))]
    simp_rw [he _ _ (hT _)]
    rw [Slots.tprod_mul_prob hc (fun _ => prob_le_one),hprod,hTprod,← mul_assoc,
      ENNReal.inv_mul_cancel hC hfin,one_mul]
  change _ = C • (Measure.infinitePi G.clocks).map (fun w i => f i (w i))
  rw [Measure.infinitePi_map_pi _ hm,← hnorm,smul_smul,ENNReal.mul_inv_cancel hC hfin,one_smul]

end Sharp.PS.Next
