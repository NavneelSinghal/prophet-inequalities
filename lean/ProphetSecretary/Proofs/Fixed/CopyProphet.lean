module

public import ProphetSecretary.Proofs.Fixed.CopyTotal
public import ProphetSecretary.Proofs.Games.Restricted
public import ProphetSecretary.Proofs.IID.Ranks
import Mathlib.Tactic.Ring

/-! The prophet difference in fix.tex:382–383. The distinguished offer
sets the common lower endpoint d. Above it the two maximum distribution
functions are exponentials of the negative tails. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Copy
open Loss Game IID.Finite

variable {F : Reduction} {ν : Law} {G : Game} {x B d : ℝ}

private theorem exceed_max (h : G.bounded B) [IsFiniteMeasure G.ν] (hx : 0 ≤ x) :
    exceed G.sample G.M x = 1 -
      (∏' i : G.active, (1-(G.law i).real (Ioi x))) * exp (-G.ν.real (Ioi x)) := by
  have := sample_prob h
  have he : {w | x < G.M w} = {w | G.M w ≤ x}ᶜ := by ext; simp
  rw [← maximum_cdf h hx,exceed,he,
    measureReal_compl (measurableSet_le G.measurable_M measurable_const),probReal_univ]
  rfl

private theorem dirac_tail (d x : ℝ) :
    1-(Measure.dirac d).real (Ioi x) = ind (d ≤ x) := by
  by_cases hx : d ≤ x
  · simp [ind,hx,measureReal_def,Set.indicator,not_lt.mpr hx]
  · simp [ind,hx,measureReal_def,Set.indicator,lt_of_not_ge hx]

private theorem ordinary_exceed (h : F.base) (hx : 0 ≤ x) :
    exceed F.E.G.sample F.E.G.M x = 1 - ind (F.d ≤ x) * exp (-F.logTotal.real (Ioi x)) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have : IsFiniteMeasure F.E.G.ν := by rw [h.2.1]; infer_instance
  have hd : F.E.G.law 0 = Measure.dirac F.d := h.2.2.2.2.1
  have hf : F.labels.Finite := h.2.2.1.subset fun _ hi => hi.1
  have ha : h.2.2.1.toFinset = insert 0 hf.toFinset := by
    ext i
    by_cases hi : i = 0
    · simp [hi,h.2.2.2.1]
    simp [hi,Reduction.labels,Normal.ordinary,Game.without]
  have hi : 0 ∉ hf.toFinset := by simp [Reduction.labels,Normal.ordinary,Game.without]
  rw [exceed_max hB hx,h.2.1,total_exp h hx,
    Reduction.finite_label_prod h.2.2.1 (fun i => 1-(F.E.G.law i).real (Ioi x)),
    Reduction.finite_label_prod hf (fun i => 1-F.tail i x),ha,Finset.prod_insert hi,hd,dirac_tail]
  simp [Reduction.tail]

private theorem restricted_exceed (h : (restricted d ν 1).bounded B)
    [IsFiniteMeasure ν] (hx : 0 ≤ x) :
    let R := restricted d ν 1
    exceed R.sample R.M x = 1 - ind (d ≤ x) * exp (-ν.real (Ioi x)) := by
  intro R
  have : IsFiniteMeasure R.ν := ‹IsFiniteMeasure ν›
  have hf : R.active.Finite := finite_singleton 0
  have ha : hf.toFinset = {0} := by ext; simp [R,restricted]
  rw [exceed_max (G := R) h hx,Reduction.finite_label_prod hf
    (fun i => 1-(R.law i).real (Ioi x)),ha,Finset.prod_singleton]
  change 1-(1-(Measure.dirac d).real (Ioi x))*_ = _
  rw [dirac_tail]
  rfl

private theorem layer (h : G.bounded B) : IntegrableOn (exceed G.sample G.M) (Ioi 0) ∧
    G.P = G.J + ∫ y in Ioi (0:ℝ), exceed G.sample G.M y := by
  have hn : 0 ≤ᵐ[G.sample] G.M := .of_forall G.M_nonneg
  exact ⟨exceed_integrable (integrable_M h) hn,
    congrArg (G.J + ·) ((integrable_M h).integral_eq_integral_meas_lt hn)⟩

theorem prophet (h : F.base) (hν : F.referenceLaw ν) :
    (restricted F.d ν 1).P - F.E.G.P =
      ∫ y in Ioi F.d, exp (-(F.logTotal.real (Ioi y))) - exp (-(ν.real (Ioi y))) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  obtain ⟨B,hB⟩ := hν.2.2.1
  have hr : (restricted F.d ν 1).bounded (max B F.d) :=
    PS.Restricted.bounded ⟨(d_pos h).le,le_max_right _ _⟩ hν.1
      (hB.mono fun _ hy => ⟨(d_pos h).le.trans hy.1,hy.2.trans (le_max_left _ _)⟩) zero_le_one
  obtain ⟨_,hg⟩ := h.1.1.1
  obtain ⟨hir,her⟩ := layer hr
  obtain ⟨hig,heg⟩ := layer hg
  rw [her,heg,h.1.2.1,show (restricted F.d ν 1).J = 1 from rfl,add_sub_add_left_eq_sub,
    ← integral_sub hir hig,← integral_Ici_eq_integral_Ioi (x := F.d)]
  have he : Ioi (0:ℝ) ∩ Ici F.d = Ici F.d := inter_eq_right.mpr
    (fun _ hx => (d_pos h).trans_le hx)
  conv_rhs => rw [← he,← setIntegral_indicator measurableSet_Ici]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [restricted_exceed hr (le_of_lt hy),ordinary_exceed h (le_of_lt hy)]
  by_cases hd : F.d ≤ y
  · rw [indicator_of_mem hd]
    simp [ind,hd]
  · rw [indicator_of_notMem hd]
    simp [ind,hd]

end Sharp.Fixed.Copy
