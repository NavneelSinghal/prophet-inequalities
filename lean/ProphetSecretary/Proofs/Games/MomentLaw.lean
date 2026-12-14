module

public import ProphetSecretary.Proofs.Games.MomentAnalytic
public import ProphetSecretary.Proofs.Games.CutTime
import Mathlib.Tactic.Linarith

/-! Calibration determines the distribution of the selected amount,
including the atom at expiry. See ps/cap.tex, Lemma lem:moment. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

variable {G : Game} {B : ℝ}

theorem source_index {w : Sample} {e : Event} (he : e ∈ G.events w) :
    source e ∈ G.indices := by
  rcases he with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
  · exact Or.inr ⟨i,hi,rfl⟩
  · exact Or.inl rfl

theorem winning_measurable (G : Game) (j : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {w | ∃ e ∈ G.events w,
      amount e = G.M w ∧ source e = j ∧ amount e ∈ A} := by
  have he : {w | ∃ e ∈ G.events w, amount e = G.M w ∧ source e = j ∧ amount e ∈ A} =
      ⋃ i : Ticket, {w | G.visible w i ∧ amount (readEvent w i) = G.M w ∧
        source (readEvent w i) = j ∧ amount (readEvent w i) ∈ A} := by
    ext w
    simp only [mem_ofPred_eq,mem_events,mem_iUnion]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,h⟩
      exact ⟨i,hi,h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨_,⟨i,hi,rfl⟩,h⟩
  rw [he]
  refine .iUnion fun i => ?_
  have hm := measurable_readEvent i
  exact (G.measurable_visible i).inter ((measurableSet_eq_fun hm.snd.snd G.measurable_M).inter
    ((measurableSet_eq_fun hm.snd.fst measurable_const).inter (hm.snd.snd hA)))

theorem picked_selection (h : G.bounded B) (hl : G.Legal G.optimal)
    (hcal : G.calibrated) (hc : 0 ≤ c) {A : Set ℝ} (hA : MeasurableSet A) :
    G.sample {w | G.picked w ≠ expiry ∧ amount (G.picked w) ∈ A} =
      ENNReal.ofReal c * G.sample (G.M ⁻¹' A) := by
  have := sample_prob h
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  obtain ⟨_,_,_,hu,hs,_⟩ := hcal
  let S (j : G.indices) := {w | G.picked w ≠ expiry ∧ source (G.picked w) = j ∧
    amount (G.picked w) ∈ A}
  let W (j : G.indices) := {w | ∃ e ∈ G.events w,
    amount e = G.M w ∧ source e = j ∧ amount e ∈ A}
  have hS : {w | G.picked w ≠ expiry ∧ amount (G.picked w) ∈ A} = ⋃ j, S j := by
    ext w
    rw [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨he,ha⟩
      have hp := (G.play_mem_or_expiry G.optimal (0,w)).resolve_right he
      exact ⟨⟨_,source_index hp⟩,he,rfl,ha⟩
    · rintro ⟨j,he,_,ha⟩
      exact ⟨he,ha⟩
  have hW : G.M ⁻¹' A =ᵐ[G.sample] ⋃ j, W j := by
    filter_upwards [hu] with w hw
    change G.M w ∈ A ↔ w ∈ ⋃ j, W j
    rw [mem_iUnion]
    constructor
    · intro ha
      obtain ⟨e,he,hm⟩ := hw.2.exists
      exact ⟨⟨_,source_index he⟩,e,he,hm,rfl,hm.symm ▸ ha⟩
    · rintro ⟨j,e,_,hm,_,ha⟩
      exact hm ▸ ha
  have hdS : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.2.1.symm.trans hj.2.1))
  have hdW : Pairwise (Function.onFun (AEDisjoint G.sample) W) := by
    intro i j hij
    refine measure_mono_null ?_ (ae_iff.mp hu)
    rintro w ⟨⟨a,ha,hm,hi,_⟩,⟨b,hb,hn,hj,_⟩⟩ hw
    exact hij (Subtype.ext (hi.symm.trans ((congrArg source
      (hw.2.unique ⟨ha,hm⟩ ⟨hb,hn⟩)).trans hj)))
  have hSm (j : G.indices) : MeasurableSet (S j) :=
    (measurableSet_eq_fun hm measurable_const).compl.inter
      ((measurableSet_eq_fun hm.snd.fst measurable_const).inter (hm.snd.snd hA))
  rw [hS,measure_congr hW,measure_iUnion hdS hSm,
    measure_iUnion₀ hdW (fun j => (winning_measurable G j hA).nullMeasurableSet),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  have he : G.sample.real (S j) = c * G.sample.real (W j) := hs j j.property A hA
  have ht := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul hc,ofReal_measureReal,ofReal_measureReal] at ht
  exact ht

theorem picked_law (h : G.bounded B) (hl : G.Legal G.optimal)
    (hcal : G.calibrated) (hc : 0 ≤ c) :
    G.sample.map (fun w => amount (G.picked w)) =
      ENNReal.ofReal (1-c) • Measure.dirac 0 + ENNReal.ofReal c • G.sample.map G.M := by
  have := sample_prob h
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  let T := {w | G.picked w = expiry}
  have ht : MeasurableSet T := measurableSet_eq_fun hm measurable_const
  have he : G.sample T = ENNReal.ofReal (1-c) := by
    have hu : G.sample.real T = 1-c := hcal.2.2.2.2.2.1
    rw [← hu,ofReal_measureReal]
  ext A hA
  have hy : Measurable (fun w => amount (G.picked w)) := hm.snd.snd
  rw [Measure.map_apply hy hA, add_apply, smul_apply, smul_apply,
    Measure.map_apply G.measurable_M hA, smul_eq_mul, smul_eq_mul,
    ← picked_selection h hl hcal hc hA, ← he]
  let R := {w | G.picked w ≠ expiry ∧ amount (G.picked w) ∈ A}
  have hd : Disjoint T R := disjoint_left.mpr fun _ ht hr => hr.1 ht
  by_cases hz : 0 ∈ A
  · have hs : (fun w => amount (G.picked w)) ⁻¹' A = T ∪ R := by
      ext w
      by_cases hw : G.picked w = expiry
      · simp [hw,T,R,amount,expiry,hz]
      · simp [hw,T,R]
    rw [hs,measure_union' hd ht, Measure.dirac_apply_of_mem hz,mul_one]
  · have hs : (fun w => amount (G.picked w)) ⁻¹' A = R := by
      ext w
      by_cases hw : G.picked w = expiry
      · simp [hw,R,amount,expiry,hz]
      · simp [hw,R]
    rw [hs]; simp [hz,R]

theorem picked_second (h : G.bounded B) (hl : G.Legal G.optimal)
    (hcal : G.calibrated) (hc : 0 ≤ c) (hc' : c ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    (∫ w, pos (x-amount (G.picked w))^2 ∂G.sample) =
      (1-c)*x^2 + c*(∫ w, pos (x-G.M w)^2 ∂G.sample) := by
  have := sample_prob h
  let f := fun y : ℝ => pos (x-y)^2
  have hf : Measurable f := by unfold f pos; fun_prop
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  have hy : Measurable (fun w => amount (G.picked w)) := hm.snd.snd
  have hi : Integrable f (G.sample.map G.M) := by
    rw [integrable_map_measure hf.aestronglyMeasurable G.measurable_M.aemeasurable]
    apply Integrable.of_bound (hf.comp G.measurable_M).aestronglyMeasurable (x^2)
    refine .of_forall fun w => ?_
    change ‖pos (x-G.M w)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (G.M_nonneg w)) hx) 2
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  change (∫ w, f (amount (G.picked w)) ∂G.sample) = _
  rw [← integral_map hy.aemeasurable hf.aestronglyMeasurable, picked_law h hl hcal hc,
    integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top) (hi.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,
    integral_map G.measurable_M.aemeasurable hf.aestronglyMeasurable, smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc'), ENNReal.toReal_ofReal hc,
    show f 0 = x^2 by simp [f,pos,hx]]

/-- ps/cap.tex, equation cap:variance. -/
def variance_bound (G : Game) : Prop :=
  ∀ x ≥ (0:ℝ), 2*G.A 0 x + c*((∫ w, pos (x-G.M w)^2 ∂G.sample) - (G.excess 0 x)^2) ≤
    ∫ w, pos (x-amount (G.picked w))^2 ∂G.sample

theorem shortfall_bound {E : Normal} (h : E.valid) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hv : variance_bound E.G) (x : ℝ) (hx : 0 ≤ x) :
    2*c*E.G.excess 0 x ≤ (1-c)*x^2 + c*(E.G.excess 0 x)^2 := by
  obtain ⟨he,_,_,hb,_,hcal,_⟩ := h
  have hu := hv x hx
  rw [picked_second hb (Cut.legal_opt hb he.1.2.1 he.2.1) hcal hc hc' hx] at hu
  have hg := (hcal.2.1 x hx).1
  unfold gap at hg
  linarith only [hu,hg]

end Sharp.PS.Moment
