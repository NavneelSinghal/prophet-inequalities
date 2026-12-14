module

public import ProphetSecretary.Proofs.Games.RaiseData
public import ProphetSecretary.Proofs.Games.ProphetLabelLaw
public import ProphetSecretary.Proofs.Games.FirstReachLaw

/-! Laws of the raised label and the game before restoring erased offers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Raise
open Game
variable {G : Game} {i : ℕ} {y : ℝ} {μ : Law}

theorem raised_bound (h : Setup G i y) : (G.raised i y).bounded G.V := by
  obtain ⟨ho,hu⟩ := h.bound.2.2.1 i h.active
  have := ho.1
  have := sample_prob h.bound
  have : IsProbabilityMeasure (Z G i y) := by unfold Z; infer_instance
  let f (p : ℝ × ℝ) := max p.1 p.2
  let ν := ((G.law i).prod (Z G i y)).map f
  have hm : Measurable f := measurable_fst.max measurable_snd
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hz : ∀ᵐ x ∂Z G i y, x < y :=
    normalized_ae (ae_restrict_mem measurableSet_Iio) h.level.1
  have hh : ∀ᵐ x ∂ν, x ∈ Icc 0 G.V := by
    refine (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ho.2.1.and hu),
      Measure.quasiMeasurePreserving_snd.ae hz] with p hp hq
    exact ⟨hp.1.trans (le_max_left _ _),max_le hp.2 (hq.le.trans h.level.2)⟩
  have hi : Integrable id ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable G.V ?_
    filter_upwards [hh] with x hx
    simpa only [id_eq,norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  exact Prophet.bounded_change (μ := ν) h.bound i
    ⟨inferInstance,hh.mono fun _ hx => hx.1,hi⟩ (hh.mono fun _ hx => hx.2)

private theorem raised_count (h : Setup G i y) : (G.raised i y).finiteCount := by
  have hf := h.unit.2.2
  rw [finiteCount,intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi] at hf ⊢
  rw [tsum_eq_add_tsum_ite i]
  refine ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp hf).1,ENNReal.add_lt_top.mpr ⟨?_,?_⟩⟩
  · have := ((raised_bound h).2.2.1 i h.active).1.1
    rw [ite_eq_left (show i ∈ (G.raised i y).active from h.active)]
    exact measure_lt_top _ _
  · refine lt_of_le_of_lt (tsum_le_tsum ?_) (ENNReal.add_lt_top.mp hf).2
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simp [raised,change,hj]

private theorem old_count (h : Setup G i y) : (old G i y).finiteCount := by
  refine lt_of_le_of_lt ?_ (raised_count h)
  rw [intensity,intensity,add_apply,add_apply,Measure.sum_apply _ measurableSet_Ioi,
    Measure.sum_apply _ measurableSet_Ioi]
  refine add_le_add (Measure.restrict_le_self _) (tsum_le_tsum fun k => ?_)
  by_cases hk : k = i
  · simp [old,raised,change,hk]
  by_cases hm : k ∈ G.active
  · simp only [old,raised,change,Function.update_of_ne hk,hm,ite_true,hk,ite_false,
      Measure.restrict_apply measurableSet_Ioi,inter_self]
    rw [erase,add_apply,smul_apply,Measure.dirac_apply,indicator_of_notMem
      (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _),smul_zero,add_zero]
    exact Measure.restrict_le_self _
  · simp [old,raised,change,hm]

private theorem erase_ok {B : ℝ} (ho : Offer μ) (hc : ∀ᵐ x ∂μ, x ≤ B)
    (hB : 0 ≤ B) (y : ℝ) : Offer (erase μ y) ∧ ∀ᵐ x ∂erase μ y, x ≤ B := by
  have := ho.1
  have hp : IsProbabilityMeasure (erase μ y) := by
    refine ⟨?_⟩
    rw [erase,add_apply,Measure.restrict_apply_univ,smul_apply,smul_eq_mul,
      measure_univ,mul_one,← compl_Ici,measure_add_measure_compl measurableSet_Ici,measure_univ]
  have hs : ∀ᵐ x ∂erase μ y, x ∈ Icc 0 B := by
    apply ae_add_measure_iff.mpr
    exact ⟨ae_restrict_of_ae (ho.2.1.and hc),Measure.ae_smul_measure (by simp [hB]) _⟩
  refine ⟨⟨hp,hs.mono fun _ hx => hx.1,Integrable.of_bound measurable_id.aestronglyMeasurable B ?_⟩,
    hs.mono fun _ hx => hx.2⟩
  filter_upwards [hs] with x hx
  simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2

private theorem old_bound (h : Setup G i y) : (old G i y).bounded G.V := by
  refine ⟨h.bound.1,h.bound.2.1,?_,ae_restrict_of_ae h.bound.2.2.2.1,
    lt_of_le_of_lt (Measure.restrict_le_self _) h.bound.2.2.2.2.1,fun x hx =>
    lt_of_le_of_lt (measure_mono (Ioi_subset_Ioi hx.le)) (old_count h)⟩
  intro k hk
  by_cases he : k = i
  · simp only [old,he,ite_true]
    exact (raised_bound h).2.2.1 i h.active
  · simp only [old,he,ite_false]
    obtain ⟨ho,hu⟩ := h.bound.2.2.1 k hk
    exact erase_ok ho hu h.bound.1 y

/-- The probability sent to zero includes the initial atom at zero.
Only strictly positive marks need to be restored. -/
private theorem erase_restore (ho : Offer μ) (y : ℝ) :
    erase μ y + μ.restrict (Ioo 0 y) =
      μ + (μ.restrict (Ioo 0 y) univ) • Measure.dirac 0 := by
  let ρ := μ.restrict (Iio y)
  have hp : ρ.restrict (Ioi 0) = μ.restrict (Ioo 0 y) := by
    unfold ρ
    rw [Measure.restrict_restrict measurableSet_Ioi,Ioi_inter_Iio]
  have hz : ρ.restrict (Iic 0) = ρ {0} • Measure.dirac 0 := by
    have ha : Iic (0:ℝ) =ᵐ[ρ] ({0} : Set ℝ) := by
      filter_upwards [ae_restrict_of_ae (s := Iio y) ho.2.1] with x hx
      exact ⟨fun h => le_antisymm h hx,fun h => (show x = 0 from h).le⟩
    rw [Measure.restrict_congr_set ha,Measure.restrict_singleton]
  have he : ρ = μ.restrict (Ioo 0 y) + ρ {0} • Measure.dirac 0 := by
    have hh := Measure.restrict_add_restrict_compl (μ := ρ) (measurableSet_Ioi (a := (0:ℝ)))
    rw [compl_Ioi,hp,hz] at hh
    exact hh.symm
  have hu : μ (Iio y) = μ.restrict (Ioo 0 y) univ + ρ {0} := by
    have hh := congrArg (fun σ : Law => σ univ) he
    simpa only [ρ,Measure.restrict_apply_univ,add_apply,smul_apply,smul_eq_mul,measure_univ,
      mul_one] using hh
  have hs : μ.restrict (Ici y) + (μ.restrict (Ioo 0 y) + ρ {0} • Measure.dirac 0) = μ := by
    rw [← he]
    unfold ρ
    rw [← compl_Ici,Measure.restrict_add_restrict_compl measurableSet_Ici]
  rw [erase,hu,add_smul]
  calc
    _ = μ.restrict (Ici y) + (μ.restrict (Ioo 0 y) + ρ {0} • Measure.dirac 0) +
        (μ.restrict (Ioo 0 y) univ) • Measure.dirac 0 := by ac_rfl
    _ = _ := by rw [hs]

theorem laws (h : Setup G i y) :
    (old G i y).restores (G.raised i y) (G.erased i y) ∧
    (old G i y).bounded G.V ∧ (G.raised i y).bounded G.V := by
  have ho := old_bound h
  have hr := raised_bound h
  obtain ⟨hf,hp⟩ := First.stream_pos h.unit
  have hz : (old G i y).ν {0} = 0 :=
    nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_le_self _) h.unit.1.2.2.le)
  refine ⟨⟨⟨⟨⟨G.V,ho⟩,h.unit.1.2.1,hz⟩,h.unit.2.1,old_count h⟩,
    ⟨⟨⟨G.V,hr⟩,h.unit.1.2⟩,h.unit.2.1,raised_count h⟩,rfl,?_,?_,?_⟩,ho,hr⟩
  · have he : Iio y =ᵐ[G.ν] Ioo 0 y := by
      filter_upwards [hp] with x hx
      exact ⟨fun h' => ⟨hx,h'⟩,fun h' => h'.2⟩
    simp only [erased,Nat.zero_ne_add_one,ite_false,marks,raised,change,old]
    rw [← Measure.restrict_congr_set he,← compl_Ici,
      Measure.restrict_add_restrict_compl measurableSet_Ici]
  · intro j hj
    by_cases he : j = i+1
    · simp [erased,he]
    rw [erased,ite_eq_right he]
    have : IsFiniteMeasure (G.marks j) := by
      cases j with
      | zero => exact ⟨hf⟩
      | succ k =>
        have := (h.bound.2.2.1 k (by simpa [indices,old] using hj)).1.1
        exact (inferInstance : IsFiniteMeasure (G.law k))
    exact ⟨measure_lt_top _ _,(ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hx.1⟩
  · intro k hk
    by_cases he : k = i
    · simp [old,erased,he]
    simp only [old,raised,change,he,ite_false,erased,Nat.succ.injEq,marks,
      Function.update_of_ne he]
    exact erase_restore (h.bound.2.2.1 k hk).1 y

end Sharp.PS.Raise
