module

public import ProphetSecretary.Proofs.Games.MassAfter
public import ProphetSecretary.Proofs.Games.TrialContact

/-! A sequence of trials at the lower endpoint of the ordinary support
and one subsequence for all the limiting probabilities in cap.tex. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game

variable {E : Normal}

private theorem contact_sequence (h : E.valid) :
    ∃ J : ℕ → ℕ, (∀ n, J n ∈ E.ordinary.indices) ∧
      Tendsto (fun n => E.contactError (J n)) atTop (𝓝 0) := by
  obtain ⟨hat,hseq⟩ := contact_verified E h
  by_cases ha : ∀ j ∈ E.ordinary.indices, E.G.marks j {E.a} = 0
  · let S := {x : ℝ | 0 < x ∧ ∃ j ∈ E.ordinary.indices, supports (E.G.marks j) x}
    have he : E.a = sInf S := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hp : 0 < E.a := h.2.2.2.2.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hn : S.Nonempty := by
      by_contra h'
      rw [not_nonempty_iff_eq_empty.mp h',Real.sInf_empty] at he
      exact hp.ne' he
    obtain ⟨y,hy,ht,hs⟩ := exists_seq_tendsto_sInf hn ⟨0,fun _ hx => hx.1.le⟩
    choose J hJ hsu using fun n => (hs n).2
    rw [← he] at ht
    exact ⟨J,hJ,(hseq ha J y (fun n => ⟨hJ n,(hs n).1,hsu n⟩) hy ht).1⟩
  push Not at ha
  obtain ⟨j,hj,hp⟩ := ha
  refine ⟨fun _ => j,fun _ => hj,?_⟩
  simp only [(hat j hj (pos_iff_ne_zero.mpr hp)).1,tendsto_const_nhds]

private theorem transfer {a : ℝ} {J : ℕ → ℕ} {f g : ℕ → ℝ}
    (he : Tendsto (fun n => E.contactError (J n)) atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 a)) (hf : ∀ n, |f n-g n| ≤ E.contactError (J n)) :
    Tendsto f atTop (𝓝 a) := by
  have hh : Tendsto (fun n => f n - g n) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun _ => abs_nonneg _) hf)
  simpa only [sub_add_cancel,zero_add] using hh.add hg

theorem limits (h : E.valid) : ∃ J : ℕ → ℕ, ∃ q α R : ℝ, Limits E J q α R := by
  obtain ⟨J,hJ,he⟩ := contact_sequence h
  have hb := h.2.2.2.1
  have := sample_prob hb
  have := sample_prob (show E.ordinary.bounded E.G.V from bounded_without hb 1)
  let f (n : ℕ) := (E.qExcept (J n),E.G.α (J n),after E (J n))
  have hf (n : ℕ) : f n ∈ Icc E.q 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
    have ha := after_bounds h (J n)
    exact ⟨⟨Contact.q_le h _,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩,
      ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩,
      ha.1,ha.2.trans (Floor.R_le_one h.1 _ _)⟩
  obtain ⟨⟨q,α,R⟩,⟨hq,hα,hR⟩,φ,hφ,ht⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq hf
  let L := J ∘ φ
  have hq' : Tendsto (fun n => E.qExcept (L n)) atTop (𝓝 q) := ht.fst_nhds
  have hR' : Tendsto (fun n => after E (L n)) atTop (𝓝 R) := ht.snd_nhds.snd_nhds
  have he' : Tendsto (fun n => E.contactError (L n)) atTop (𝓝 0) :=
    he.comp hφ.tendsto_atTop
  have hr : Tendsto (fun n => E.G.R (L n) E.a) atTop (𝓝 (c*E.p*q)) :=
    transfer he' (hq'.const_mul (c*E.p)) (fun _ => le_add_of_nonneg_right (abs_nonneg _))
  have ha : Tendsto (fun n => E.G.A (L n) E.a) atTop (𝓝 ((E.a-E.d)*c*E.p*q)) :=
    transfer he' (hq'.const_mul ((E.a-E.d)*c*E.p)) (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  exact ⟨L,q,α,R,fun n => hJ (φ n),hq,hα,⟨hR.1,le_of_tendsto_of_tendsto' hR' hr
    (fun n => (after_bounds h _).2)⟩,hq',ht.snd_nhds.fst_nhds,hR',hr,ha⟩

end Sharp.PS.Mass
