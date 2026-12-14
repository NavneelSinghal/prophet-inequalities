module

public import ProphetSecretary.Proofs.Games.MomentLaw
public import ProphetSecretary.Proofs.Games.NextStep
public import ProphetSecretary.Proofs.Games.ClipReach
public import ProphetSecretary.Proofs.Finite.Half
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game


/- Summing the source-by-source selection identities gives the law of the
selected amount away from expiry. Its total mass gives expiry probability.
Its first moment and the optimal score then determine expected duration. -/

variable {G : Game} {B : ℝ}

theorem selected_total (h : G.bounded B) (hl : G.Legal G.optimal)
    (hw : G.uniqueWinner)
    (hs : ∀ j ∈ G.indices, ∀ A, MeasurableSet A → G.selected j A = c * G.won j A)
    {A : Set ℝ} (hA : MeasurableSet A) :
    G.sample {w | G.picked w ≠ expiry ∧ amount (G.picked w) ∈ A} =
      ENNReal.ofReal c * G.sample (G.M ⁻¹' A) := by
  have := sample_prob h
  have hc : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 1/2) Finite.half_c
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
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
      exact ⟨⟨_,Moment.source_index hp⟩,he,rfl,ha⟩
    · rintro ⟨j,he,_,ha⟩
      exact ⟨he,ha⟩
  have hW : G.M ⁻¹' A =ᵐ[G.sample] ⋃ j, W j := by
    filter_upwards [hw] with w hu
    change G.M w ∈ A ↔ w ∈ ⋃ j, W j
    rw [mem_iUnion]
    constructor
    · intro ha
      obtain ⟨e,he,hm⟩ := hu.2.exists
      exact ⟨⟨_,Moment.source_index he⟩,e,he,hm,rfl,hm.symm ▸ ha⟩
    · rintro ⟨j,e,_,hm,_,ha⟩
      exact hm ▸ ha
  have hdS : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.2.1.symm.trans hj.2.1))
  have hdW : Pairwise (Function.onFun (AEDisjoint G.sample) W) := by
    intro i j hij
    refine measure_mono_null ?_ (ae_iff.mp hw)
    rintro w ⟨⟨a,ha,hm,hi,_⟩,⟨b,hb,hn,hj,_⟩⟩ hu
    exact hij (Subtype.ext (hi.symm.trans ((congrArg source
      (hu.2.unique ⟨ha,hm⟩ ⟨hb,hn⟩)).trans hj)))
  have hSm (j : G.indices) : MeasurableSet (S j) :=
    (measurableSet_eq_fun hm measurable_const).compl.inter
      ((measurableSet_eq_fun hm.snd.fst measurable_const).inter (hm.snd.snd hA))
  rw [hS,measure_congr hW,measure_iUnion hdS hSm,
    measure_iUnion₀ hdW (fun j => (Moment.winning_measurable G j hA).nullMeasurableSet),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  have he : G.sample.real (S j) = c * G.sample.real (W j) := hs j j.property A hA
  have ht := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul hc,ofReal_measureReal,ofReal_measureReal] at ht
  exact ht

private theorem score_split (h : G.bounded B) (hb : G.bonus = 0)
    (hl : G.Legal G.optimal) :
    G.value G.optimal - G.J*G.duration = ∫ w, amount (G.picked w) ∂G.sample := by
  have := sample_prob h
  have hi := integrable_score h hl
  have hj := Clip.elapsed_int h hl
  have he : Integrable (fun z => amount (G.play G.optimal z)) (uniform.prod G.sample) := by
    simpa [score,hb,Pi.sub_def] using hi.sub (hj.const_mul G.J)
  have ht : (∫ z, elapsed (G.play G.optimal z) ∂uniform.prod G.sample) = G.duration := by
    rw [integral_prod _ hj]
    change (∫ _t, G.duration ∂uniform) = _
    simp
  rw [← ht,← integral_const_mul,value,← integral_sub hi (hj.const_mul G.J)]
  simp only [score,hb,zero_mul,add_zero,add_sub_cancel_right]
  rw [integral_prod _ he]
  change (∫ _t, (∫ w, amount (G.picked w) ∂G.sample) ∂uniform) = _
  simp

theorem close (h : G.Extremal) (hw : G.uniqueWinner)
    (hs : ∀ j ∈ G.indices, ∀ A, MeasurableSet A → G.selected j A = c * G.won j A) :
    G.expiryProb = 1-c ∧ G.duration = c := by
  obtain ⟨⟨⟨B,hB⟩,hb,_⟩,hJ,hV⟩ := h
  have := sample_prob hB
  have hc : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 1/2) Finite.half_c
  have hl := Cut.legal_opt hB hb hJ
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  let T := {w | G.picked w ≠ expiry}
  let X := fun w => amount (G.picked w)
  have hT : MeasurableSet T := (measurableSet_eq_fun hm measurable_const).compl
  have hX : Measurable X := hm.snd.snd
  have he : (G.sample.restrict T).map X = ENNReal.ofReal c • G.sample.map G.M := by
    ext A hA
    rw [Measure.map_apply hX hA,Measure.restrict_apply (hX hA),inter_comm,
      smul_apply,smul_eq_mul,Measure.map_apply G.measurable_M hA]
    exact selected_total hB hl hw hs hA
  constructor
  · have ht := congrArg (fun μ : Law => μ.real univ) he
    simp [measureReal_def,Measure.map_apply hX MeasurableSet.univ,ENNReal.toReal_ofReal hc] at ht
    have heq : G.expiryProb = G.sample.real Tᶜ := by simp [expiryProb,prob,T,compl_ofPred]
    rw [heq]
    rw [probReal_compl_eq_one_sub hT,show G.sample.real T = c from ht]
  · have hx : (∫ w, X w ∂G.sample) = c * ∫ w, G.M w ∂G.sample := by
      have heq : X = T.indicator X := by
        ext w
        by_cases hw : G.picked w = expiry
        · simp [X,T,hw,amount,expiry]
        · exact (indicator_of_mem (show w ∈ T from hw) X).symm
      calc
        _ = ∫ w in T, X w ∂G.sample := by rw [← integral_indicator hT,← heq]
        _ = _ := by
          change (∫ w, id (X w) ∂G.sample.restrict T) = _
          rw [← integral_map hX.aemeasurable measurable_id.aestronglyMeasurable,he,
            integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hc,
            integral_map G.measurable_M.aemeasurable measurable_id.aestronglyMeasurable]
          rfl
    have hu := score_split hB hb hl
    rw [Next.optimal hB hb hJ,hV,Game.P,hx] at hu
    apply mul_left_cancel₀ hJ.ne'
    linarith only [hu]

end Sharp.PS.Cal
