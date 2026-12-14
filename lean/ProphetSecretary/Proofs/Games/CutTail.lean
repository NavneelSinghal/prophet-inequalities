module

public import ProphetSecretary.Proofs.Games.Pending
public import ProphetSecretary.Proofs.Games.LocalFiniteness

/-! The largest discarded label is an upper bound on the loss from
discarding labels beyond the cutoff. Its expectation tends to zero
uniformly in the pending set and the remaining time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game
variable {G : Game} {B : ℝ}

def tail (G : Game) (m : ℕ) (w : Sample) :=
  ⨆ i : ℕ, if i ∈ G.active ∧ m ≤ i then max (w.1 i).2 0 else (0:ℝ)

theorem tail_meas (G : Game) (m : ℕ) : Measurable (tail G m) :=
  Measurable.iSup fun i => Measurable.ite (MeasurableSet.const _)
    (((measurable_pi_apply i).comp measurable_fst).snd.max measurable_const) measurable_const

theorem tail_nonneg (G : Game) (m : ℕ) (w : Sample) : 0 ≤ tail G m w := by
  unfold tail
  apply Real.iSup_nonneg
  intro i
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem tail_le (G : Game) (m : ℕ) {w : Sample} {x : ℝ} (hx : 0 ≤ x)
    (hu : ∀ i ∈ G.active, m ≤ i → (w.1 i).2 ≤ x) : tail G m w ≤ x := by
  refine ciSup_le fun i => ?_
  split_ifs with h
  · exact max_le (hu _ h.1 h.2) hx
  · exact hx

theorem labels_bounded (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, ∀ i ∈ G.active, (w.1 i).2 ≤ B :=
  (amounts_bounded h).mono fun w hw i hi =>
    hw ((w.1 i).1,i+1,(w.1 i).2) (Or.inl ⟨i,hi,rfl⟩)

theorem le_tail {w : Sample} (hu : ∀ i ∈ G.active, (w.1 i).2 ≤ B)
    {i m : ℕ} (hi : i ∈ G.active) (hm : m ≤ i) : (w.1 i).2 ≤ tail G m w := by
  have hb : BddAbove (range (fun j => if j ∈ G.active ∧ m ≤ j then max (w.1 j).2 0 else (0:ℝ))) := by
    refine ⟨max B 0,?_⟩
    rintro _ ⟨j,rfl⟩
    dsimp only
    split_ifs with hh
    · exact max_le_max (hu j hh.1) le_rfl
    · exact le_max_right _ _
  refine le_trans ?_ (le_ciSup hb i)
  rw [ite_eq_left ⟨hi,hm⟩]
  exact le_max_left _ _

theorem tail_bound (h : G.bounded B) (m : ℕ) :
    ∀ᵐ w ∂G.sample, ‖tail G m w‖ ≤ B := by
  filter_upwards [labels_bounded h] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (tail_nonneg _ _ _)]
  exact tail_le _ _ h.1 fun i hi _ => hw i hi

theorem tail_int (h : G.bounded B) (m : ℕ) : Integrable (tail G m) G.sample := by
  have := sample_prob h
  exact Integrable.of_bound (tail_meas G m).aestronglyMeasurable B (tail_bound h m)

theorem tail_limit (h : G.bounded B) :
    Tendsto (fun m => ∫ w, tail G m w ∂G.sample) atTop (𝓝 0) := by
  have := sample_prob h
  have hf (k : ℕ) := finite_labels h (cutoff_pos k).le (h.2.2.2.2.2 _ (cutoff_pos k))
  rw [← integral_zero Sample ℝ (μ:=G.sample)]
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun m => (tail_meas G m).aestronglyMeasurable) (integrable_const _) (tail_bound h) ?_
  filter_upwards [ae_all_iff.mpr hf] with w hw
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun m => ha.trans_le (tail_nonneg _ _ _),?_⟩
  intro b hb
  obtain ⟨k,hk⟩ := (cutoff_tendsto.eventually (gt_mem_nhds hb)).exists
  obtain ⟨N,hN⟩ := (hw k).bddAbove
  filter_upwards [eventually_gt_atTop N] with m hm
  refine lt_of_le_of_lt (tail_le _ _ (cutoff_pos k).le ?_) hk
  intro i hi hmi
  exact le_of_not_gt fun hh => hm.not_ge (hmi.trans (hN ⟨hi,hh⟩))


theorem tail_subset (h : G.bounded B) (S : Set ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) (m : ℕ) :
    (∫ w, tail (G.subset S s) m w ∂(G.subset S s).sample) ≤
    ∫ w, tail G m w ∂G.sample := by
  let T := G.active ∩ S
  let H : Game := {G with active := T}
  have hw : H.bounded B := bounded_active_subset h inter_subset_left
  have ht := bounded_subset h S hs
  have := clocks_prob ht
  have := batches_prob ht
  have := clocks_prob hw
  have := batches_prob hw
  let f := fun v : ℕ → ℝ × ℝ => tail H m (v,fun _ => (0,fun _ => (0,0)))
  have hf : Measurable f := (tail_meas H m).comp (measurable_id.prodMk measurable_const)
  have he : (∫ w, tail (G.subset S s) m w ∂(G.subset S s).sample) = ∫ w, tail H m w ∂H.sample :=
    (integral_pull (measurePreserving_fst (μ:=Measure.infinitePi (G.subset S s).clocks)
      (ν:=Measure.infinitePi (G.subset S s).batches)) hf).trans
      (integral_pull (measurePreserving_fst (μ:=Measure.infinitePi H.clocks)
      (ν:=Measure.infinitePi H.batches)) hf).symm
  have hp := Pending.project_map h (S:=T) inter_subset_left
  rw [he,← integral_pull hp (tail_meas H m)]
  refine integral_mono_ae (hp.integrable_comp_of_integrable (tail_int hw m)) (tail_int h m) ?_
  filter_upwards [labels_bounded h] with w hu
  refine tail_le H m (tail_nonneg _ _ _) ?_
  intro i hi hmi
  have he' : (Pending.project T w).1 i = w.1 i := by simp [Pending.project,Pending.mark,show i ∈ T from hi]
  rw [he']
  exact le_tail hu hi.1 hmi


end Sharp.PS.Cut
