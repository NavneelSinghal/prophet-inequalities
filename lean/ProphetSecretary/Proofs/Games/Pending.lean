module

public import ProphetSecretary.Proofs.Games.Truncate

/-! Adding pending labels cannot lower the value. The player ignores those
labels in the current decision and in the history of later decisions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B : ℝ} {S : Set ℕ}

namespace Pending

def mark (S : Set ℕ) (i : ℕ) : ℝ → ℝ := if i ∈ S then id else fun _ => 0

def project (S : Set ℕ) : Sample → Sample :=
  Prod.map (fun v i => Prod.map id (mark S i) (v i)) id

theorem project_map (h : G.bounded B) (hS : S ⊆ G.active) :
    MeasurePreserving (project S) G.sample {G with active := S}.sample := by
  have := clocks_prob h
  have := batches_prob h
  have hf (i : ℕ) : MeasurePreserving (Prod.map id (mark S i)) (G.clocks i)
      ({G with active := S}.clocks i) := by
    by_cases hi : i ∈ S
    · simpa [clocks,mark,hi,hS hi] using (MeasurePreserving.id (uniform.prod (G.law i)))
    · have hp : IsProbabilityMeasure (if i ∈ G.active then G.law i else Measure.dirac 0) := by
        split_ifs with ha
        · exact (h.2.2.1 i ha).1.1
        · infer_instance
      simp only [mark,clocks,hi,ite_false]
      apply (MeasurePreserving.id uniform).prod
      exact ⟨measurable_const, by rw [Measure.map_const,measure_univ,one_smul]⟩
  exact (PS.Cut.mapFamily hf).prod (MeasurePreserving.id (Measure.infinitePi G.batches))

def keep (S : Set ℕ) (e : Event) := source e = 0 ∨ source e - 1 ∈ S

def ignoreOthers (S : Set ℕ) (r : Policy) : Policy :=
  fun u E e => keep S e ∧ r u {b ∈ E | keep S b} e

theorem events_project (hS : S ⊆ G.active) (w : Sample) :
    {e ∈ G.events w | keep S e} = {G with active := S}.events (project S w) := by
  ext e
  constructor
  · rintro ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,hk⟩
    · have hs : i ∈ S := by simpa [keep,source] using hk
      exact Or.inl ⟨i,hs,by simp [project,mark,hs]⟩
    · exact Or.inr ⟨_,hp,rfl⟩
  · rintro (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
    · change i ∈ S at hi
      exact ⟨Or.inl ⟨i,hS hi,by simp [project,mark,hi]⟩,by simp [keep,source,hi]⟩
    · exact ⟨Or.inr ⟨_,hp,rfl⟩,Or.inl rfl⟩

theorem candidates_eq (hS : S ⊆ G.active) (r : Policy) (z : ℝ × Sample) :
    G.candidates (ignoreOthers S r) z =
      {G with active := S}.candidates r (Prod.map id (project S) z) := by
  have he (e : Event) : {b ∈ {b ∈ G.events z.2 | b.1 < e.1} | keep S b} =
      {b ∈ {b ∈ G.events z.2 | keep S b} | b.1 < e.1} := by
    ext b
    simp only [mem_ofPred_eq,and_assoc,and_comm]
  unfold candidates eligible ignoreOthers
  simp only [Prod.map_fst,Prod.map_snd,id_eq,← events_project hS,he]
  ext
  simp only [mem_ofPred_eq,and_assoc]

theorem legal (h : G.bounded B) (hS : S ⊆ G.active) {r : Policy}
    (hr : {G with active := S}.Legal r) : G.Legal (ignoreOthers S r) := by
  have := sample_prob h
  have mp := (MeasurePreserving.id uniform).prod (project_map h hS)
  refine legal_of_decisions ?_ ?_
  · intro e he
    simp_rw [candidates_eq hS]
    exact measurable_candidates_comp hr mp.measurable (he.comp measurable_snd)
  · simp_rw [candidates_eq hS]
    exact mp.quasiMeasurePreserving.ae hr.2.2

end Pending

theorem V_active_mono (h : G.bounded B) (hS : S ⊆ G.active) :
    {G with active := S}.V ≤ G.V := by
  have := sample_prob h
  have mp := (MeasurePreserving.id uniform).prod (Pending.project_map h hS)
  refine csSup_le ⟨_,wait,{G with active := S}.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  refine le_trans (le_of_eq ?_) (value_le_V h (Pending.legal h hS hr))
  unfold value
  let H : Game := {G with active := S}
  refine (integral_pull mp (g:=fun z => H.score (H.play r z))
    (H.measurable_score.comp hr.1)).symm.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  exact congrArg (fun E => G.score (first E)) (Pending.candidates_eq hS r z).symm

theorem v_mono {G : Game} {B s : ℝ} (h : G.bounded B) (hs : s ∈ Icc 0 1)
    {S T : Set ℕ} (hST : S ⊆ T) : G.v S s ≤ G.v T s :=
  V_active_mono (S := G.active ∩ S) (bounded_subset h T hs) (fun _ hi => ⟨hi.1,hST hi.2⟩)

end Sharp.Game
