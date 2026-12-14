module

public import ProphetSecretary.Proofs.Games.SlotsSuperpose
import Mathlib.Tactic.Linarith

/-! Early offers above a fixed level in ps/at.tex, Lemma lem:slope.
We bound a union over all labels and all mark bands. This also applies
at level zero when the total intensity of positive offers is finite. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Sharp.PS.Slots
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B x s δ : ℝ}

theorem intensity_subset (G : Game) (S : Set ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (G.subset S s).intensity ≤ G.intensity := by
  have hν : ENNReal.ofReal s • G.ν ≤ G.ν := by
    intro A
    rw [smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hs.2)
  exact (add_le_add hν le_rfl).trans (G.intensity_active_subset (inter_subset_left (t:=S)))

theorem count_subset (S : Set ℕ) (hs : s ∈ Icc 0 1) (hc : G.intensity (Ioi x) < ⊤) :
    (G.subset S s).count x ≤ G.count x :=
  ENNReal.toReal_mono hc.ne (G.intensity_subset S hs _)

private theorem early_eq (G : Game) (x δ : ℝ) :
    {w | ∃ e ∈ G.events w, e.1 ≤ δ ∧ x < amount e} =
      (⋃ k, (fun w : Sample => w.2 k) ⁻¹' (avoid (Iic δ ×ˢ Ioi x))ᶜ) ∪
      (⋃ i, {w : Sample | i ∈ G.active ∧ w.1 i ∈ Iic δ ×ˢ Ioi x}) := by
  ext w
  simp only [mem_ofPred_eq,mem_union,mem_iUnion,mem_preimage,mem_compl_iff,avoid,
    not_disjoint_iff]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,ht,hx⟩
    · exact Or.inr ⟨i,hi,ht,hx⟩
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      exact Or.inl ⟨k,p,hk,ht,hx⟩
  · rintro (⟨k,p,hk,ht,hx⟩|⟨i,hi,ht,hx⟩)
    · exact ⟨_,Or.inr ⟨p,mem_iUnion.mpr ⟨k,hk⟩,rfl⟩,ht,hx⟩
    · exact ⟨_,Or.inl ⟨i,hi,rfl⟩,ht,hx⟩

theorem measurable_early (G : Game) (x δ : ℝ) :
    MeasurableSet {w | ∃ e ∈ G.events w, e.1 ≤ δ ∧ x < amount e} := by
  rw [early_eq]
  have hm : MeasurableSet (Iic δ ×ˢ Ioi x) := measurableSet_Iic.prod measurableSet_Ioi
  exact (MeasurableSet.iUnion fun k =>
    (measurable_snd.eval (a := k)) (avoid_measurable hm).compl).union
      (MeasurableSet.iUnion fun i => (MeasurableSet.const (i ∈ G.active)).inter
        ((show Measurable (fun w : Sample => w.1 i) from measurable_fst.eval) hm))

private theorem batch_hit_le (ν : Law) [IsFiniteMeasure ν] {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) : batchLaw ν (avoid A)ᶜ ≤ uniform.prod ν A := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (batchLaw ν).real (avoid A)ᶜ ≤ (uniform.prod ν).real A
  rw [measureReal_compl (avoid_measurable hA), probReal_univ, measureReal_def,
    avoid_probability _ hA, ENNReal.toReal_ofReal (exp_pos _).le]
  linarith [add_one_le_exp (-(uniform.prod ν).real A)]

theorem measure_early_le (h : G.bounded B) (hx : 0 ≤ x) (δ : ℝ) :
    G.sample {w | ∃ e ∈ G.events w, e.1 ≤ δ ∧ x < amount e} ≤
      uniform (Iic δ) * G.intensity (Ioi x) := by
  have hm : MeasurableSet (Iic δ ×ˢ Ioi x) := measurableSet_Iic.prod measurableSet_Ioi
  rw [early_eq, intensity, add_apply, Measure.sum_apply _ measurableSet_Ioi,
    ← sum_band_tail _ hx, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine (measure_union_le _ _).trans (add_le_add
    ((measure_iUnion_le _).trans ?_) ((measure_iUnion_le _).trans ?_))
  · apply tsum_le_tsum
    intro k
    have := band_finite h k
    exact ((batch_marginal h k).measure_preimage (avoid_measurable hm).compl.nullMeasurableSet).le.trans
      ((batch_hit_le _ hm).trans_eq (Measure.prod_prod _ _))
  · apply tsum_le_tsum
    intro i
    by_cases hi : i ∈ G.active
    · simp only [hi,true_and,ite_true,Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hx)]
      have := (h.2.2.1 i hi).1.1
      exact ((label_marginal h i hi).measure_preimage hm.nullMeasurableSet).le.trans_eq
        (Measure.prod_prod _ _)
    · simp [hi]

theorem prob_early_le (h : G.bounded B) (hx : 0 ≤ x) (hc : G.intensity (Ioi x) < ⊤)
    (hδ : δ ∈ Ioo (0:ℝ) 1) :
    prob G.sample (fun w => ∃ e ∈ G.events w, e.1 ≤ δ ∧ x < amount e) ≤ δ * G.count x := by
  have hu : uniform.real (Iic δ) = δ := by
    rw [uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      min_eq_right hδ.2.le,Real.volume_real_Ioc_of_le hδ.1.le,sub_zero]
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top uniform _) hc.ne)
    (measure_early_le h hx δ)
  rw [measureReal_def] at hu
  rw [ENNReal.toReal_mul, hu] at he
  exact he

end Sharp.Game
