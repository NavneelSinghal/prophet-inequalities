module

public import ProphetSecretary.Proofs.Fixed.RaisedSchedule
public import ProphetSecretary.Proofs.Fixed.CentralData
public import ProphetSecretary.Proofs.Fixed.RankQuantile
public import ProphetSecretary.Proofs.Extremal
import Mathlib.Tactic.Linarith

/-! Raise the reference stream while keeping the ordinary labels and their
logarithmic measures fixed (fix.tex, comparison with a raised stream). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.Fixed

private theorem total_upper {F : Reduction} (h : F.base) {A : ℝ} (hc : F.bounded A) :
    ∀ᵐ y ∂F.logTotal, y ≤ max 0 (F.d + A) := by
  have := Copy.total_finite h
  let B := max 0 (F.d + A)
  rw [ae_iff]
  simp only [not_le]
  change F.logTotal (Ioi B) = 0
  rw [← measureReal_eq_zero_iff,Copy.total_tail h (show 0 ≤ B from le_max_left _ _)]
  refine (tsum_congr (g := fun _ : F.labels => (0:ℝ)) ?_).trans tsum_zero
  intro i
  have := Loss.prob h i.property
  have ht : F.tail i B = 0 := (measureReal_eq_zero_iff).mpr
    (measure_eq_zero_iff_ae_notMem.mpr ((hc i i.property).mono fun _ hy =>
      not_lt.mpr ((show _ ≤ F.d + A by linarith only [hy]).trans (le_max_right _ _))))
  simp [Reduction.logTail,ht]

theorem raised_plan {F : Reduction} (h : F.base) {a z G : ℝ} (hr : centralRange F.l a)
    (hz : reference F.l a z) (_hs : scale F.l a z G) (hd : F.d = G*u F.l a)
    (hg : G = 1 + ∫ y, max (y-F.d) (G*z) ∂F.logTotal) (hc : F.bounded (cap F.l a z)) :
    ∃ p : Schedule, let L := {F with G := G, plan := p}
                    L.base ∧ L.a = a ∧ raised L.l a z G (Central.liftLaw L z) p ∧
                    C*(restricted F.d (Central.liftLaw L z) 1).P ≤
                      (restricted F.d (Central.liftLaw L z) 1).V := by
  have := Copy.total_finite h
  have hG : 1 ≤ G := by
    refine le_trans (le_add_of_nonneg_right ?_) hg.ge
    exact integral_nonneg_of_ae ((Rank.total_gt h).mono fun _ hy =>
      (sub_nonneg.mpr hy.le).trans (le_max_left _ _))
  let f := fun y : ℝ => max y (F.d + G*z)
  let ν := F.logTotal.map f
  have hf : Measurable f := measurable_id.max measurable_const
  have hm : ν.real univ = F.l := by
    rw [← Copy.total_mass h,measureReal_def,measureReal_def,Measure.map_apply hf MeasurableSet.univ]
    simp
  have hy : ∀ᵐ y ∂ν, F.d + G*z ≤ y :=
    ae_map_iff hf.aemeasurable (measurableSet_le measurable_const measurable_id) |>.mpr
      (.of_forall fun _ => le_max_right _ _)
  let B := max (max 0 (F.d + cap F.l a z)) (F.d + G*z)
  have hb : ∀ᵐ y ∂ν, y ≤ B :=
    ae_map_iff hf.aemeasurable (measurableSet_le measurable_id measurable_const) |>.mpr
      ((total_upper h hc).mono fun _ hu => max_le_max hu le_rfl)
  have he : G = 1 + ∫ y, y-F.d ∂ν := by
    unfold ν
    rw [integral_map hf.aemeasurable (show Measurable (fun y : ℝ => y-F.d) from
      measurable_id.sub measurable_const).aestronglyMeasurable]
    refine hg.trans (congrArg (1 + ·) (integral_congr_ae (.of_forall fun y => ?_)))
    unfold f
    rw [eq_sub_iff_add_eq,← max_add_add_right,sub_add_cancel,add_comm (G*z)]
  have hν : ν univ < ⊤ := measure_lt_top _ _
  have hu : ∀ᵐ y ∂ν, y ∈ Icc 0 B := (hy.and hb).mono fun _ hu =>
    ⟨(add_nonneg (Loss.d_pos h).le (mul_nonneg (zero_le_one.trans hG) hz.1.le)).trans hu.1,hu.2⟩
  rw [hd] at hy he
  obtain ⟨p,hp⟩ := raised_schedule hr.1 hr.2 hz.1 hG hν hm hy ⟨B,hb⟩ he
  refine ⟨p,?_,hp.1,hp,PS.restricted_stream.2 _ (Loss.d_pos h).le ν 1
    zero_le_one hν ⟨B,hu⟩⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_,_,_,hl⟩ := h
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_,hG,?_,hl⟩
  · change p.α ∈ Ioo (0:ℝ) 1
    rw [hp.1]
    exact ⟨lt_of_lt_of_le (by norm_num) hr.2.1,lt_of_le_of_lt hr.2.2 (by norm_num)⟩
  · change F.d = G * u F.l p.α
    rw [hp.1,hd]

end Sharp.Fixed
