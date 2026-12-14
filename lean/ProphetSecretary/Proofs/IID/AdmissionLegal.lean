module

public import ProphetSecretary.Proofs.IID.AdmissionData
import ProphetSecretary.Proofs.Games.Play
import ProphetSecretary.Proofs.Games.NextAfter

/-! Measurability of the admission rules on all arrays, including ties. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Admission.Rule
open Ranked Game

variable {I : Ranked} {r : Rule}

private theorem game_play (hr : r.Valid I.rate) :
    Measurable (I.game.play r.policy) := by
  apply measurable_play
  intro t
  let e := fun w => readEvent w t
  have he : Measurable e := measurable_readEvent t
  have hd (w : Sample) :
      (∃ b ∈ {a ∈ I.game.events w | a.1 < (e w).1}, source b = 1) ↔
      (w.1 0).1 < (e w).1 := by
    constructor
    · rintro ⟨_,⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,ht⟩,hb⟩
      · have : i = 0 := Nat.succ.inj hb
        subst i
        exact ht
      · simp [source] at hb
    · exact fun hz => ⟨_,⟨Or.inl ⟨0,rfl,rfl⟩,hz⟩,rfl⟩
  have hm : Measurable (fun w : Sample =>
      r.policy 0 {a ∈ I.game.events w | a.1 < (e w).1} (e w)) := by
    unfold policy
    simp_rw [hd]
    have hs := measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst).fst he.fst
    exact Measurable.ite (measurableSet_eq_fun he.snd.fst measurable_const)
      (measurableSet_setOfPred.mp (measurableSet_le measurable_const he.fst))
      (measurableSet_setOfPred.mp (measurableSet_le he.snd.snd
        (Measurable.ite hs (hr.am.comp he.fst) (hr.bm.comp he.fst))))
  exact measurable_snd ((I.game.measurable_event he).inter (measurableSet_setOfPred.mpr hm))

/-- Repeating the same batch in every band gives exactly the desired set of points. -/
private theorem chosen_meas (hr : r.Valid I.rate) : Measurable (I.chosen r.policy) := by
  let read (z : Experiment) : ℝ × Sample :=
    (z.2.1, fun _ => (z.1,I.d), fun _ => z.2.2)
  have he : Measurable read :=
    measurable_snd.fst.prodMk ((Measurable.of_eval fun _ =>
      measurable_fst.prodMk measurable_const).prodMk (Measurable.of_eval fun _ => measurable_snd.snd))
  have eq : I.chosen r.policy = I.game.play r.policy ∘ read := by
    funext z
    simp [chosen,select,points,play,read,events,game,restricted,stream,iUnion_const]
  exact eq.symm ▸ (game_play hr).comp he

theorem legal (hr : r.Valid I.rate) : I.legal r.policy := by
  refine ⟨chosen_meas hr,?_⟩
  let add (z : Experiment × (ℝ × ℝ)) : Experiment :=
    (z.1.1,z.1.2.1,PS.Next.push z.2 z.1.2.2)
  have hp : Measurable (fun z : Experiment × (ℝ × ℝ) => PS.Next.push z.2 z.1.2.2) := by
    refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i => ?_)
    cases i with
    | zero => exact measurable_snd
    | succ i => exact (measurable_pi_apply i).comp measurable_fst.snd.snd.snd
  have ha : Measurable add :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hp)
  simpa only [Function.comp_def,chosen,add,PS.Next.push_cloud] using (chosen_meas hr).comp ha

end Sharp.IID.Admission.Rule
