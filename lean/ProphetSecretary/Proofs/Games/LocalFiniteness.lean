module

public import ProphetSecretary.Proofs.Games.Play
public import ProphetSecretary.Proofs.Games.SlotsMaximum
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

/-! Local finiteness and attainment in ps/at.tex, and legality of the
first-positive rule used in ps/cap.tex. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Sharp.PS.Slots
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B x : ℝ}

theorem finite_labels (h : G.bounded B) (hx : 0 ≤ x) (hc : G.intensity (Ioi x) < ⊤) :
    ∀ᵐ ω ∂G.sample, {i ∈ G.active | x < (ω.1 i).2}.Finite := by
  let s (i : ℕ) := {ω : Sample | i ∈ G.active ∧ x < (ω.1 i).2}
  apply ae_finite_setOfPred_mem (s := s)
  rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi] at hc
  refine ne_of_lt (lt_of_le_of_lt (b := G.ν (Ioi x) + _) ?_ hc)
  apply le_add_left
  apply tsum_le_tsum
  intro i
  by_cases hi : i ∈ G.active
  · simp only [ite_eq_left hi,Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hx)]
    simpa [s,hi,preimage] using ((mark_marginal h i hi).measure_preimage
      (measurableSet_Ioi (a := x)).nullMeasurableSet).le
  · simp [s,hi]

theorem batch_tail_bound (ν : Law) [IsFiniteMeasure ν] (hx : 0 ≤ x) :
    maxLaw ν (Ioi x) ≤ ν (Ioi x) := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (maxLaw ν).real (Ioi x) ≤ ν.real (Ioi x)
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,compl_Iic,
    measureReal_def, maxLaw_Iic ν hx, ENNReal.toReal_ofReal (exp_pos _).le]
  linarith [Real.add_one_le_exp (-ν.real (Ioi x))]

theorem finite_batches (h : G.bounded B) (hx : 0 ≤ x) (hc : G.intensity (Ioi x) < ⊤) :
    ∀ᵐ ω ∂G.sample, {k | x < batchMax (ω.2 k)}.Finite := by
  let s (k : ℕ) := {ω : Sample | x < batchMax (ω.2 k)}
  apply ae_finite_setOfPred_mem (s := s)
  have ht := (stream_le_intensity G _).trans_lt hc
  rw [← sum_band_tail _ hx] at ht
  apply ne_of_lt
  apply lt_of_le_of_lt _ ht
  apply tsum_le_tsum
  intro k
  have := band_finite h k
  have hm : MeasurePreserving batchMax (G.batches k) (maxLaw (G.ν.restrict (band k))) :=
    ⟨measurable_batchMax,rfl⟩
  exact ((hm.comp (batch_marginal h k)).measure_preimage
    (measurableSet_Ioi (a := x)).nullMeasurableSet).le.trans (batch_tail_bound _ hx)

theorem finite_above (h : G.bounded B) (hx : 0 ≤ x) (hc : G.intensity (Ioi x) < ⊤) :
    ∀ᵐ ω ∂G.sample, {e ∈ G.events ω | x < amount e}.Finite := by
  filter_upwards [finite_labels h hx hc, finite_batches h hx hc] with ω hl hs
  have hb : (⋃ k ∈ {k | x < batchMax (ω.2 k)}, cloud (ω.2 k)).Finite :=
    hs.biUnion (fun k _ => (finite_Iio (ω.2 k).1).image _)
  have hu := (hl.image (fun i => ((ω.1 i).1,i+1,(ω.1 i).2))).union
    (hb.image (fun p => (p.1,0,p.2)))
  apply hu.subset
  rintro _ ⟨he,hx'⟩
  obtain ⟨i,hi,rfl⟩ := mem_events.mp he
  rcases i with i|⟨k,j⟩
  · exact Or.inl ⟨i,⟨hi,hx'⟩,rfl⟩
  · have hh : x < batchMax (ω.2 k) := by
      by_contra! hle
      exact (not_lt.mpr (((batchMax_le_iff _ _).mp hle).2 j hi)) hx'
    exact Or.inr ⟨_,mem_iUnion₂.mpr ⟨k,hh,⟨j,hi,rfl⟩⟩,rfl⟩


theorem locally_finite (h : G.bounded B) :
    ∀ᵐ ω ∂G.sample, ∀ x : ℝ, 0 < x → {e ∈ G.events ω | x < amount e}.Finite := by
  have ha (n : ℕ) := finite_above h (x := 1/((n:ℝ)+1)) (by positivity)
    (h.2.2.2.2.2 _ (by positivity))
  filter_upwards [ae_all_iff.mpr ha] with ω hω x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
  have hl : 1/((n:ℝ)+1) < x := (one_div_lt (by positivity) hx).mpr (by linarith)
  exact (hω n).subset (fun _ he => ⟨he.1,hl.trans he.2⟩)

theorem maximum_attained (h : G.bounded B) :
    ∀ᵐ ω ∂G.sample, 0 < G.M ω → ∃ e ∈ G.events ω, amount e = G.M ω := by
  filter_upwards [locally_finite h,amounts_bounded h] with ω hf hb hm
  let x := G.M ω / 2
  have hx : 0 < x := half_pos hm
  have hs : {e ∈ G.events ω | x < amount e}.Nonempty := by
    by_contra hn
    have hl := M_le_of_forall (G := G) (ω := ω) hx.le
      (fun e he => le_of_not_gt (fun h' => hn ⟨e,he,h'⟩))
    exact (half_lt_self hm).not_ge hl
  obtain ⟨e,⟨he,ha⟩,hemax⟩ := exists_max_image _ amount (hf x hx) hs
  have hbe : BddAbove (insert (0:ℝ) (amount '' G.events ω)) := by
    refine ⟨B,?_⟩
    rintro y (rfl | ⟨z,hz,rfl⟩)
    · exact h.1
    · exact hb _ hz
  refine ⟨e,he,le_antisymm (le_csSup hbe (Or.inr ⟨_,he,rfl⟩))
    (M_le_of_forall (hx.trans ha).le ?_)⟩
  intro b hb'
  rcases le_or_gt (amount b) x with h'|h'
  · exact h'.trans ha.le
  · exact hemax _ ⟨hb',h'⟩

theorem legal_firstPositive (h : G.bounded B) (hc : G.finiteCount) :
    G.Legal firstPositive := by
  have := sample_prob h
  apply legal_of_decisions
  · intro e he
    exact (measurable_snd (G.measurable_event he)).inter
      (measurableSet_lt measurable_const (he.snd.snd.comp measurable_snd))
  · have hs := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving.ae
      (finite_above h le_rfl hc)
    filter_upwards [hs] with z hz hne
    obtain ⟨e,he,hl⟩ := exists_min_image _ Prod.fst hz hne
    exact ⟨e,he,hl⟩


end Sharp.Game
