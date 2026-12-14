module

public import ProphetSecretary.Proofs.Games.Truncate

/-! Every strictly positive observed amount is eventually retained.
Bounded convergence therefore gives convergence of the benchmarks. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game

variable {G : Game} {B : ℝ}

theorem mem_event_le {w : Sample} (hu : ∀ e ∈ G.events w, amount e ≤ B) (hB : 0 ≤ B)
    {e : Event} (he : e ∈ G.events w) : amount e ≤ G.M w := by
  refine le_csSup ⟨B,?_⟩ (Or.inr ⟨e,he,rfl⟩)
  rintro _ (rfl | ⟨d,hd,rfl⟩)
  · exact hB
  · exact hu d hd

theorem M_tends (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, Tendsto (fun m => (cut G m).M (out m w)) atTop (𝓝 (G.M w)) := by
  have hh (m : ℕ) := (out_map h m).quasiMeasurePreserving.ae (amounts_bounded (bounded h m))
  filter_upwards [cloud_band h, amounts_bounded h, ae_all_iff.mpr hh] with w hw hu hm
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    by_cases hn : y < 0
    · exact .of_forall fun _ => hn.trans_le (M_nonneg _ _)
    obtain ⟨e,he,hye⟩ : ∃ e ∈ G.events w, y < amount e := by
      by_contra! hle
      exact hy.not_ge (M_le_of_forall (not_lt.mp hn) hle)
    have hpos := (not_lt.mp hn).trans_lt hye
    have hc := cutoff_tendsto.eventually (gt_mem_nhds hpos)
    rcases he with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
    · filter_upwards [hc,eventually_gt_atTop i] with m hcut hi'
      apply hye.trans_le
      apply mem_event_le (hm m) h.1
      refine Or.inl ⟨i,⟨hi,hi'⟩,?_⟩
      change cutoff m < (w.1 i).2 at hcut
      simp [out,mark,hi',rnd,hcut]
    · filter_upwards [hc] with m hcut
      exact hye.trans_le (mem_event_le (hm m) h.1
        (Or.inr ⟨p,by rw [stream_out w hw];exact ⟨hp,hcut⟩,rfl⟩))
  · intro y hy
    refine .of_forall fun m => lt_of_le_of_lt (M_le_of_forall (M_nonneg G w) ?_) hy
    rintro e (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
    · have hle : (w.1 i).2 ≤ G.M w := mem_event_le (e:=((w.1 i).1,i+1,(w.1 i).2))
        hu h.1 (Or.inl ⟨i,hi.1,rfl⟩)
      change mark m i (w.1 i).2 ≤ _
      rw [mark,ite_eq_left (show i < m from hi.2),rnd]
      split
      · exact hle
      · exact M_nonneg G w
    · rw [stream_out w hw] at hp
      exact mem_event_le hu h.1 (Or.inr ⟨p,hp.1,rfl⟩)

theorem P_tends (h : G.bounded B) : Tendsto (fun m => (cut G m).P) atTop (𝓝 G.P) := by
  have := sample_prob h
  have he (m : ℕ) : (cut G m).P = G.J + ∫ w, (cut G m).M (out m w) ∂G.sample := by
    rw [integral_pull (out_map h m) (cut G m).measurable_M]
    rfl
  simp_rw [he]
  refine Tendsto.const_add _ (tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun m => ((cut G m).measurable_M.comp (out_map h m).measurable).aestronglyMeasurable)
    (integrable_const _) ?_ (M_tends h))
  intro m
  filter_upwards [(out_map h m).quasiMeasurePreserving.ae (M_le (bounded h m))] with w hw
  rwa [Real.norm_eq_abs,abs_of_nonneg (M_nonneg _ _)]

end Sharp.PS.Cut
