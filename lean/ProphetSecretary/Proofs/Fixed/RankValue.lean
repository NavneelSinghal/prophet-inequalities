module

public import ProphetSecretary.Proofs.Fixed.RankValuePath

/-! Average over the sure offer's arrival time and the pending labels.
On each such slice the switched policy realizes the stated improvement. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Rank
open Loss Reduction Game Gain Gain.Info
variable {F : Reduction} {A S : Finset ℕ} {t : ℝ} {w : Sample}


theorem slice_zero (h : F.base) (hr : Regular F) (hS : ↑S = F.labels) (hA : A ⊆ S)
    (ht : t ∈ Ico 0 1) (hg : ∀ᵐ w ∂F.E.G.sample, Good F t w) :
    (∫ w, (slice S A t (earlier F t)).indicator (errorAt F t) w ∂F.E.G.sample) = 0 := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hs : ↑A ⊆ F.labels := by rw [← hS]; exact Finset.coe_subset.mpr hA
  have hs' : ↑S ⊆ F.E.G.active := by rw [hS]; exact fun _ hi => hi.1
  have hm := slice_meas S A t (earlier_meas hr t)
  have hd := err_meas h hs t
  rw [integral_indicator hm]
  calc
    _ = ∫ w in slice S A t (earlier F t), err F A t (view A w) ∂F.E.G.sample := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem hm] with w hw hw'
      exact error_slice h hw hS hA ht hw'
    _ = _ := by
      rw [← integral_map (view_meas A).aemeasurable hd.aestronglyMeasurable,
        slice_map hB hs' hA ht (earlier_meas hr t),integral_smul_measure,
        integral_map (future_meas A t).aemeasurable hd.aestronglyMeasurable,
        err_zero h hs ht,smul_zero]

theorem switch_value (h : F.base) (hr : Regular F) : F.copy + F.gain = F.E.G.value (switch F) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have hb : F.improvement =ᵐ[F.E.G.sample] better F := by
    filter_upwards [time_ae h] with w hw
    simp only [better,branch,paid,rem_eq (Ioc_subset_Icc_self hw)]
    rfl
  have hl := switch_legal h hr
  have hi := paid_int hB hl (fun _ _ _ => rfl)
  have he : Integrable (Function.uncurry (errorAt F)) (uniform.prod F.E.G.sample) :=
    (clock_map h).integrable_comp_of_integrable ((better_int h hr).sub hi)
  rw [gain,add_sub_cancel,integral_congr_ae hb,← paid_value hB hl (fun _ _ _ => rfl),
    ← sub_eq_zero,← integral_sub (better_int h hr) hi,
    ← integral_pull (clock_map h) (g := fun w => better F w-paid F.E.G (switch F) w)
      ((better_meas h hr).sub (paid_meas hl))]
  change (∫ z, Function.uncurry (errorAt F) z ∂uniform.prod F.E.G.sample) = 0
  rw [integral_prod _ he]
  have ht : ∀ᵐ t ∂uniform, t ∈ Ico (0:ℝ) 1 := by
    rw [uniform,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Ico_self ht
  apply integral_eq_zero_of_ae
  filter_upwards [ht,good_ae h,he.prod_right_ae] with t ht hg hi
  change (∫ w, errorAt F t w ∂F.E.G.sample) = 0
  change Integrable (errorAt F t) F.E.G.sample at hi
  have hS := (finite h).coe_toFinset
  rw [integral_congr_ae (hg.mono fun w hw => error_partition h hw hS),
    integral_finsetSum _ (fun A _ => hi.indicator (slice_meas _ A t (earlier_meas hr t)))]
  exact Finset.sum_eq_zero fun A hA => slice_zero h hr hS (Finset.mem_powerset.mp hA) ht hg

theorem value (h : F.base) (hp : F.standard) : F.copy + F.gain ≤ F.E.G.V := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hr := regular_plan h hp
  rw [switch_value h hr]
  exact value_le_V hB (switch_legal h hr)

end Sharp.Fixed.Rank
