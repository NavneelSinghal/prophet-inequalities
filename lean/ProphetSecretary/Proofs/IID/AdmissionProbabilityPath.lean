module

public import ProphetSecretary.Proofs.IID.AdmissionData
public import ProphetSecretary.Proofs.IID.BellmanPath
public import ProphetSecretary.Proofs.IID.BellmanMeckePath
import all ProphetSecretary.Proofs.IID.BellmanMeckePath

/-! Characterize the choices of the rank rule at fixed anchor and test
times. Before the anchor is seen the limit is b, and after rejection
it is a. An empty admissible region accounts for intervening Poisson
points in either part of the interval. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Admission.Rule
open Ranked

variable {I : Ranked} {r : Rule} {s t u v : ℝ} {w : Batch}

theorem ranks_sound (I : Ranked) (s : ℝ) : ∀ᵐ w ∂batchLaw I.ranks, Sound w s := by
  have hh : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 ∧ t ≠ s := by
    refine Eventually.and ?_ ?_
    · rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    · rw [ae_iff]; simp [uniform]
  filter_upwards [batch_time_injective I.ranks,batch_time_ae I.ranks hh] with b hf ht
  constructor
  · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩ _ ⟨_,⟨j,_,rfl⟩,rfl⟩ he
    rw [hf he]
  · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
    exact ht i

private theorem decision (I : Ranked) (r : Rule) (s u : ℝ) (w : Batch) (p : ℝ × ℝ) :
    r.policy u {e ∈ I.points s (cloud w) | e.1 < p.1} (ordinary p) ↔
      p.2 ≤ if s < p.1 then r.a p.1 else r.b p.1 := by
  have he : (∃ e ∈ {e ∈ I.points s (cloud w) | e.1 < p.1}, source e = 1) ↔ s < p.1 := by
    constructor
    · rintro ⟨e,⟨rfl|⟨z,_,rfl⟩,ht⟩,hs⟩
      · exact ht
      · contradiction
    · exact fun hs => ⟨_,⟨Or.inl rfl,hs⟩,rfl⟩
  rw [policy,he]; simp [ordinary,source,amount]

private theorem reaches (I : Ranked) (r : Rule) (u : ℝ) (hw : Sound w s) (ht : t ≤ 1) :
    t ≤ elapsed (I.select r.policy s u (cloud w)) ↔
      (r.h ≤ s → t ≤ s) ∧ r.clear s t w := by
  change t ≤ elapsed (stop r.policy u (I.points s (cloud w))) ↔ _
  rw [Ranked.reach_iff (E := I.points s (cloud w)) (scene_finite I true s w) (hw.inj I true) ht]
  constructor
  · intro hm
    constructor
    · intro hs
      exact hm (s,1,I.d) ⟨Or.inl rfl,by simpa [policy,source] using hs⟩
    · intro p hp hreg
      have hh := (decision I r s u w p).mpr hreg.2
      exact hreg.1.not_ge (hm _ ⟨Or.inr ⟨p,hp,rfl⟩,hh⟩)
  · rintro ⟨hs,hc⟩ e ⟨he,hd⟩
    rcases he with rfl|⟨p,hp,rfl⟩
    · exact hs (by simpa [policy,source] using hd)
    · exact le_of_not_gt fun hlt => hc p hp ⟨hlt,(decision I r s u w p).mp hd⟩

theorem anchor_iff (I : Ranked) (r : Rule) (u : ℝ) (hw : Sound w s) :
    source (I.select r.policy s u (cloud w)) = 1 ↔ r.h ≤ s ∧ r.clear s s w := by
  let E := I.points s (cloud w)
  let A := eligible r.policy u E
  let d : Event := (s,1,I.d)
  have he : source (first A) = 1 ↔ firstIn A d := by
    constructor
    · intro hh
      have hn : first A ≠ expiry := by intro hf; rw [hf] at hh; contradiction
      have hm : firstIn A (first A) := stop_first (E := E) (r := r.policy) (u := u) hn
      rcases (show first A ∈ insert d (Game.pointsOf w) from hm.1.1) with h|⟨p,_,h⟩
      · exact h ▸ hm
      · rw [← h] at hh
        contradiction
    · intro hh
      have hin : A ⊆ I.scene true s w := fun _ h => h.1
      rw [PS.Slots.first_eq_of_inj ((hw.inj I true).mono hin) hh]
      rfl
  change source (first A) = 1 ↔ _
  rw [he]
  constructor
  · intro hh
    refine ⟨by simpa [d,policy,source] using hh.1.2,?_⟩
    intro p hp hr
    exact hr.1.not_ge (hh.2 _ ⟨Or.inr ⟨p,hp,rfl⟩,(decision I r s u w p).mpr hr.2⟩)
  · rintro ⟨hs,hc⟩
    refine ⟨⟨Or.inl rfl,by simpa [d,policy,source] using hs⟩,?_⟩
    rintro e ⟨he,hd⟩
    rcases he with rfl|⟨p,hp,rfl⟩
    · exact le_rfl
    · exact le_of_not_gt fun hlt => hc p hp ⟨hlt,(decision I r s u w p).mp hd⟩

theorem miss_iff (I : Ranked) (r : Rule) (u : ℝ) (hw : Sound w s) (hs : s < 1) :
    I.select r.policy s u (cloud w) = expiry ↔ s < r.h ∧ r.clear s 1 w := by
  have he : I.select r.policy s u (cloud w) = expiry ↔
      1 ≤ elapsed (I.select r.policy s u (cloud w)) := by
    constructor
    · intro h
      rw [h]
      norm_num [expiry,elapsed]
    · intro h
      by_contra hn
      have hm : I.select r.policy s u (cloud w) ∈ insert (s,1,I.d) (Game.pointsOf w) :=
        stop_mem (E := I.points s (cloud w)) (r := r.policy) (u := u) hn
      have hh := (le_min_iff.mp h).2
      rcases hm with he|he
      · rw [he] at hh
        exact hs.not_ge hh
      exact (hw.2 _ he).1.2.not_ge hh
  rw [he,reaches I r u hw le_rfl,imp_iff_not_or,not_le,or_iff_left hs.not_ge]

theorem accept_iff (I : Ranked) (r : Rule) (u : ℝ) (hw : Sound w s) (hw' : Sound w t)
    (ht : t ≤ 1) (hne : s ≠ t) (v : ℝ) :
    I.select r.policy s u (insert (t,v) (cloud w)) = (t,0,v) ↔
      (r.h ≤ s → t ≤ s) ∧ r.clear s t w ∧ v ≤ if s < t then r.a t else r.b t := by
  have he : I.points s (insert (t,v) (cloud w)) = insert (t,0,v) (I.points s (cloud w)) := by
    simp only [points,image_insert_eq,insert_comm (s,1,I.d)]
  have hf : ∀ e ∈ I.points s (cloud w), e.1 ≠ (ordinary (t,v)).1 := by
    rintro e (rfl|he)
    · exact hne
    exact (hw'.2 e he).2
  rw [select,he]
  change stop r.policy u (insert (ordinary (t,v)) (I.points s (cloud w))) = ordinary (t,v) ↔ _
  rw [inserted_iff (E := I.points s (cloud w)) (scene_finite I true s w) (hw.inj I true) ht hf]
  have hr := reaches I r u hw ht
  change (t ≤ elapsed (I.select r.policy s u (cloud w)) ∧ _) ↔ _
  rw [hr,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => decision I r s u w (t,v)

end Sharp.IID.Admission.Rule
