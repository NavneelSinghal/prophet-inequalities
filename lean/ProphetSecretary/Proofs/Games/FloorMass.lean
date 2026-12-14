module

public import ProphetSecretary.Proofs.Games.FloorR
public import ProphetSecretary.Proofs.Games.CalUnique
public import ProphetSecretary.Proofs.Games.SmallData

/-! The first moment of the maximum below a cutoff. Calibration identifies
the distribution of selected marks with a constant multiple of the
maximum law. Split it by source, then integrate the amount up to b. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game} {b : ℝ} {μ : Law}

private theorem low_nonneg (G : Game) (j : ℕ) (hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ)) :
    0 ≤ ∫ x in Iic b, x * G.R j x ∂μ :=
  integral_nonneg_of_ae (ae_restrict_of_ae (hn.mono fun _ hx => mul_nonneg hx (R_nonneg _ _ _)))

theorem sum_low (h : G.Extremal) (hm : Small.Means G) (b : ℝ) :
    Summable (fun i : G.active => ∫ x in Iic b, x * G.R (i.val+1) x ∂G.law i) := by
  have ho (i : G.active) := (h.1.1.choose_spec.2.2.1 i i.2).1
  refine Summable.of_nonneg_of_le (fun i => low_nonneg G _ (ho i).2.1) ?_ hm.1
  intro i
  have hn := (ho i).2.1
  have hi := (ho i).2.2
  refine (integral_mono_ae (xR_integrable h (i.val+1) hn hi).integrableOn
    hi.integrableOn ?_).trans (setIntegral_le_integral hi hn)
  exact ae_restrict_of_ae (hn.mono fun x hx => mul_le_of_le_one_right hx (R_le_one h _ x))

private def marked (G : Game) (j : ℕ) (μ : Law) :=
  μ.withDensity fun x => ENNReal.ofReal (G.R j x)

private theorem selected_law (h : G.Extremal) (hc : G.calibrated) :
    ENNReal.ofReal c • G.sample.map G.M =
      marked G 0 G.ν + Measure.sum (fun i : G.active => marked G (i.val+1) (G.law i)) := by
  obtain ⟨B,hB⟩ := h.1.1
  have := sample_prob hB
  have hl := Cut.legal_opt hB h.1.2.1 h.2.1
  ext A hA
  let T (j : ℕ) := {w | G.picked w ≠ expiry ∧ source (G.picked w) = j ∧ amount (G.picked w) ∈ A}
  have he : {w | G.picked w ≠ expiry ∧ amount (G.picked w) ∈ A} =
      T 0 ∪ ⋃ i : G.active, T (i.val+1) := by
    ext w
    rw [mem_ofPred_eq,mem_union,mem_iUnion]
    constructor
    · rintro ⟨hne,ha⟩
      have hp := (G.play_mem_or_expiry G.optimal (0,w)).resolve_right hne
      rcases Moment.source_index hp with hj|⟨i,hi,hj⟩
      · exact Or.inl ⟨hne,hj,ha⟩
      · exact Or.inr ⟨⟨i,hi⟩,hne,hj.symm,ha⟩
    · rintro (⟨hne,_,ha⟩|⟨i,hne,_,ha⟩) <;> exact ⟨hne,ha⟩
  have hd : Disjoint (T 0) (⋃ i : G.active, T (i.val+1)) := by
    refine disjoint_left.mpr fun w hw hh => ?_
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact Nat.succ_ne_zero i.val (hi.2.1.symm.trans hw.2.1)
  have hd' : Pairwise (Function.onFun Disjoint fun i : G.active => T (i.val+1)) := by
    intro i k hik
    exact disjoint_left.mpr fun _ hi hk => hik (Subtype.ext (Nat.succ.inj
      (hi.2.1.symm.trans hk.2.1)))
  have ht (i : G.active) : MeasurableSet (T (i.val+1)) := Cal.Label.chosen_meas hl i hA
  rw [smul_apply,smul_eq_mul,Measure.map_apply G.measurable_M hA,
    ← Cal.selected_total hB hl hc.2.2.2.1 hc.2.2.2.2.1 hA,he,
    measure_union hd (MeasurableSet.iUnion ht),measure_iUnion hd' ht,
    add_apply,Measure.sum_apply _ hA]
  congr 1
  · have hs : G.sample (T 0) = Cal.total G (Cal.sel G A) := by
      rw [Cal.sel_prob hB h.1.2.1 h.2.1 hA,selected,prob,ofReal_measureReal]
    rw [hs,Cal.total_added hB (Cal.obs_sel hB h.1.2.1 h.2.1 hA),
      marked,withDensity_apply _ hA,← lintegral_indicator hA]
    exact lintegral_congr_ae (.of_forall (Cal.added_sel hB h.1.2.1 A))
  · refine tsum_congr fun i => ?_
    change G.sample (Cal.Label.chosen G i A) = _
    rw [Cal.Label.total hB i.2 (Cal.Label.chosen_meas hl i hA),
      marked,withDensity_apply _ hA,← lintegral_indicator hA]
    exact lintegral_congr_ae (Cal.Label.chosen_mass hB h.1.2.1 i.2 A)

private theorem marked_integral (h : G.Extremal) (j : ℕ) (hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ))
    (hi : Integrable id μ) (b : ℝ) :
    (∫⁻ x, (Iic b).indicator ENNReal.ofReal x ∂marked G j μ) =
      ENNReal.ofReal (∫ x in Iic b, x * G.R j x ∂μ) := by
  have hp : 0 ≤ᵐ[μ.restrict (Iic b)] (fun x => x * G.R j x) :=
    ae_restrict_of_ae (hn.mono fun _ hx => mul_nonneg hx (R_nonneg _ _ _))
  rw [marked,lintegral_withDensity_eq_lintegral_mul μ (R_meas h j).ennreal_ofReal
      (show Measurable ((Iic b).indicator ENNReal.ofReal) from
        measurable_id.ennreal_ofReal.indicator measurableSet_Iic),
    ofReal_integral_eq_lintegral_ofReal (xR_integrable h j hn hi).integrableOn hp,
    ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Iic b
  · rw [Pi.mul_apply,indicator_of_mem hx,indicator_of_mem hx,
      mul_comm x (G.R j x),ENNReal.ofReal_mul (R_nonneg _ _ _)]
  · simp [hx]

theorem low_mass (h : G.Extremal) (hc : G.calibrated) (hm : Small.Means G) (_hb : 0 < b) :
    c * (∫ w in {w | G.M w ≤ b}, G.M w ∂G.sample) =
      (∫ x in Iic b, x * G.R 0 x ∂G.ν) +
      ∑' i : G.active, ∫ x in Iic b, x * G.R (i.val+1) x ∂G.law i := by
  obtain ⟨B,hB⟩ := h.1.1
  have hc' : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 1/2) Finite.half_c
  have hn : 0 ≤ᵐ[G.ν] (id : ℝ → ℝ) := hB.2.2.2.1.mono fun _ hx => hx.1
  have ho (i : G.active) := (hB.2.2.1 i i.2).1
  have hl (i : G.active) : 0 ≤ ∫ x in Iic b, x * G.R (i.val+1) x ∂G.law i :=
    low_nonneg G _ (ho i).2.1
  have hs : 0 ≤ ∫ x in Iic b, x * G.R 0 x ∂G.ν := low_nonneg G 0 hn
  have hp : 0 ≤ᵐ[G.sample.restrict {w | G.M w ≤ b}] G.M := .of_forall G.M_nonneg
  apply (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hc' (integral_nonneg_of_ae hp))
    (add_nonneg hs (tsum_nonneg hl))).mp
  rw [ENNReal.ofReal_add hs (tsum_nonneg hl),ENNReal.ofReal_tsum_of_nonneg hl (sum_low h hm b),
    ENNReal.ofReal_mul hc',ofReal_integral_eq_lintegral_ofReal (integrable_M hB).integrableOn hp]
  let f := (Iic b).indicator ENNReal.ofReal
  have he : (∫⁻ x, f x ∂G.sample.map G.M) =
      ∫⁻ w in {w | G.M w ≤ b}, ENNReal.ofReal (G.M w) ∂G.sample := by
    rw [lintegral_map (show Measurable ((Iic b).indicator ENNReal.ofReal) from
        measurable_id.ennreal_ofReal.indicator measurableSet_Iic) G.measurable_M,
      ← lintegral_indicator (show MeasurableSet {w | G.M w ≤ b} from G.measurable_M measurableSet_Iic)]
    rfl
  rw [← he,← smul_eq_mul,← lintegral_smul_measure,selected_law h hc,lintegral_add_measure,
    lintegral_sum_measure,marked_integral h 0 hn hm.2]
  exact congrArg (_ + ·) (tsum_congr fun i => marked_integral h _ (ho i).2.1 (ho i).2.2 b)

end Sharp.PS.Floor
