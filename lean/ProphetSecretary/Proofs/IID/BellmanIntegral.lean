module

public import ProphetSecretary.Proofs.IID.BellmanBalance
public import ProphetSecretary.Proofs.IID.BellmanCoupling
public import ProphetSecretary.Proofs.IID.BellmanMecke

/-! Integrability of the payment, stream integral and anchor budget.
Only the total absolute stream payment needs a first moment. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game

variable {I : Ranked} {s t u : ℝ} {v w : ℝ → ℝ} {q : Bool}
    {r : Policy} {b : Batch} {e : Event}

private theorem payment_bound (I : Ranked) (q : Bool) (t u : ℝ) (r : Policy) (b : Batch) :
    ‖amount (stop r u (I.scene q t b))‖ ≤ I.d + ∑ i ∈ Finset.range b.1, |(b.2 i).2| := by
  have hn := Finset.sum_nonneg (s := Finset.range b.1) (fun i _ => abs_nonneg (b.2 i).2)
  rw [norm_eq_abs]
  by_cases he : stop r u (I.scene q t b) = expiry
  · rw [he]
    simpa [amount,expiry] using add_nonneg I.hd hn
  rcases scene_mem (stop_mem he) with h|⟨i,hi,h⟩
  · rw [h]
    exact (abs_of_nonneg I.hd).le.trans (le_add_of_nonneg_right hn)
  · rw [h]
    exact (Finset.single_le_sum (f := fun i => |(b.2 i).2|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left I.hd)

theorem payment_int (hr : (I.phase q s).Legal r) :
    Integrable (fun z : ℝ × (ℝ × Batch) => amount (stop r z.1 (I.scene q z.2.1 z.2.2)))
      (uniform.prod (uniform.prod (batchLaw (I.μ s)))) :=
  ((integrable_const I.d).add (((I.sum_integrable s).comp_snd uniform).comp_snd uniform)).mono'
    (I.phase_meas q s hr).snd.snd.aestronglyMeasurable
    (.of_forall fun _ => payment_bound _ _ _ _ _ _)

private theorem unit_int {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {x : α → ℝ} (hc : ContinuousOn f (Icc 0 1)) (hx : Measurable x)
    (hu : ∀ᵐ z ∂μ, x z ∈ Icc (0:ℝ) 1) : Integrable (fun z => f (x z)) μ := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : Integrable (fun z => (Icc (0:ℝ) 1).indicator f (x z)) μ := by
    refine Integrable.of_bound ((measurable_unit hc).comp hx).aestronglyMeasurable B ?_
    filter_upwards [hu] with z hz
    rw [indicator_of_mem hz]
    exact hB _ hz
  exact hi.congr (hu.mono fun _ hz => indicator_of_mem hz _)

theorem cost_int (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hm : Measurable (fun b => stop r u (I.scene q t b))) :
    Integrable (fun b => I.cost s (I.quote v w s q t) (elapsed (stop r u (I.scene q t b))))
      (batchLaw (I.μ s)) := by
  let a := fun b => elapsed (stop r u (I.scene q t b))
  have ha : Measurable a := measurable_const.min hm.fst
  have hb : ∀ᵐ b ∂batchLaw (I.μ s), a b ∈ Icc (0:ℝ) 1 := scene_elapsed ht
  let l := fun b => if q then min t (a b) else 0
  have hl : Measurable l := by unfold l; split <;> fun_prop
  have hu : ∀ᵐ b ∂batchLaw (I.μ s), l b ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hb] with b hb
    unfold l
    split
    · exact ⟨le_min ht.1.le hb.1,(min_le_left _ _).trans ht.2.le⟩
    · exact left_mem_Icc.mpr zero_le_one
  exact ((unit_int (K_cont h hs) hl hu).add
    ((unit_int (vt_cont h hs) hl hu).sub (unit_int (vt_cont h hs) ha hb))).congr
      (hb.mono fun b hx => (cost_split h hs ht q hx).symm)

theorem reserve_int (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (hr : (I.phase q s).Legal r) (u : ℝ) :
    Integrable (fun z : ℝ × Batch => I.reserve v w s q r u z.1 z.2)
      (uniform.prod (batchLaw (I.μ s))) := by
  cases q with
  | false => exact integrable_const _
  | true =>
    have hm : Measurable (I.pre r u) := measurable_const.min
      ((I.phase_meas true s hr).comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).fst
    have hu : ∀ᵐ b ∂batchLaw (I.μ s), I.pre r u b ∈ Icc (0:ℝ) 1 :=
      (sound_ae I s 1).mono fun _ hb => pre_mem I r u hb
    have ht : ∀ᵐ t ∂uniform, t ∈ Icc (0:ℝ) 1 :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx
    have h1 := (unit_int ((ut_cont h hs).add (K_cont h hs)) hm hu).comp_snd uniform
    have h2 := (unit_int ((continuousOn_const.sup (vt_cont h hs)).add (K_cont h hs))
      measurable_id ht (f := fun t => max I.d (vt v s t) + I.K w s t)).comp_fst
        (batchLaw (I.μ s))
    have hg : MeasurableSet {z : ℝ × Batch | I.pre r u z.2 < z.1} :=
      measurableSet_lt (hm.comp measurable_snd) measurable_fst
    refine ((h1.indicator hg).add (h2.indicator hg.compl)).congr (.of_forall fun z => ?_)
    simp only [reserve,budget,ite_true,Pi.add_apply,Set.indicator,mem_ofPred_eq,
      mem_compl_iff,id_eq]
    split_ifs <;> simp only [add_zero,zero_add]

theorem reserve_mean (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (hr : (I.phase q s).Legal r) (u : ℝ) :
    (∫ t, ∫ b, I.reserve v w s q r u t b ∂batchLaw (I.μ s) ∂uniform) =
      I.target v w s q := by
  have hi := reserve_int h hs hr u
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  refine (integral_congr_ae (g := fun _ => I.target v w s q) ?_).trans
    (by simp)
  filter_upwards [sound_ae I s 1] with b hb
  cases q
  · simp [reserve,target]
  · exact budget_eq h hs (pre_mem I r u hb)

end Sharp.IID.Ranked
