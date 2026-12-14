module

public import ProphetSecretary.Proofs.Fixed.InformationPath
public import ProphetSecretary.Proofs.Fixed.InformationFirst
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.SlotsTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Gain
open Loss Reduction Game

variable {F : Reduction} {A S : Finset ℕ} {s t B : ℝ} {i : ℕ}

/-! The gain integral in fix.tex:395–445. Condition first on the sure
offer's clock, then on the subset of ordinary labels still pending.
For each such subset the earlier offers only contribute their failure
probabilities. The first positive offer formula bounds the advantage
in the remaining game on either side of the cutoff. -/
namespace Info

theorem integral_slice (h : F.base) (hr : Regular F) (hS : ↑S = F.labels) (hA : A ⊆ S)
    (ht : t ∈ Ico 0 1) (hg : ∀ᵐ w ∂F.E.G.sample, Good F t w) :
    (∫ w, (slice S A t (earlier F t)).indicator (diff F t) w ∂F.E.G.sample) =
    (coeff F.E.G S A t (earlier F t)).toReal * advantage F A t := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hs : ↑A ⊆ F.labels := by rw [← hS]; exact Finset.coe_subset.mpr hA
  have hs' : ↑S ⊆ F.E.G.active := by rw [hS]; exact fun _ hi => hi.1
  have hm := slice_meas S A t (earlier_meas hr t)
  have hd := delta_meas h hr hs t
  rw [integral_indicator hm]
  calc
    _ = ∫ w in slice S A t (earlier F t), delta F A t (view A w) ∂F.E.G.sample := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem hm] with w hw hw'
      exact diff_slice h hw hS hA ht hw'
    _ = _ := by
      rw [← integral_map (view_meas A).aemeasurable hd.aestronglyMeasurable,
        slice_map hB hs' hA ht (earlier_meas hr t),integral_smul_measure,
        integral_map (future_meas A t).aemeasurable hd.aestronglyMeasurable,
        delta_eq h hr hs ht,smul_eq_mul]

def splitInfo (F : Reduction) (S : Finset ℕ) (s : ℝ) :=
  info F S (decide (s ≤ F.a)) s

theorem conditional (hfirst : FirstOffer) (h : F.base) (hp : F.standard)
    (hu : MonotoneOn F.plan.U (Icc 0 1)) (hS : ↑S = F.labels) (ht : t ∈ Ico 0 1)
    (hg : ∀ᵐ w ∂F.E.G.sample, Good F t w) (hi : Integrable (diff F t) F.E.G.sample) :
    splitInfo F S (1-t) ≤ ∫ w, diff F t w ∂F.E.G.sample := by
  have hr := regular_plan h hp
  have he := integral_congr_ae (hg.mono fun w hw => partition h hw hS)
  rw [he,integral_finsetSum _ (fun A _ => hi.indicator (slice_meas S A t (earlier_meas hr t)))]
  unfold splitInfo info expect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  have ha := Finset.mem_powerset.mp hA
  have hs : ↑A ⊆ F.labels := by rw [← hS]; exact Finset.coe_subset.mpr ha
  rw [integral_slice h hr hS ha ht hg,← mul_assoc,weight_eq h hp hu hS.subset ha ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left (advantage_lower hfirst h hr hs ht) ENNReal.toReal_nonneg

theorem parts (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (hS : S = (finite h).toFinset) :
    Integrable (fun t => splitInfo F S (1-t)) uniform ∧
    (∫ s in (0:ℝ)..F.a, info F S true s) + (∫ s in F.a..1, info F S false s) =
      ∫ t, splitInfo F S (1-t) ∂uniform := by
  have ha := (a_mem h).1.le
  have hb := (a_mem h).2.le
  have hc : ∀ l, ContinuousOn (info F S l) (Icc 0 1) := by
    rw [hS]
    exact info_cont h hp hu
  have hl : IntervalIntegrable (info F S true) volume 0 F.a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact (hc true).mono (Icc_subset_Icc_right hb)
  have hr : IntervalIntegrable (info F S false) volume F.a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact (hc false).mono (Icc_subset_Icc_left ha)
  have el : info F S true =ᵐ[volume.restrict (uIoc 0 F.a)] splitInfo F S := by
    rw [uIoc_of_le ha]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp [splitInfo,hs.2]
  have er : info F S false =ᵐ[volume.restrict (uIoc F.a 1)] splitInfo F S := by
    rw [uIoc_of_le hb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp [splitInfo,hs.1.not_ge]
  have il := hl.congr_ae el
  have ir := hr.congr_ae er
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    simpa only [sub_zero,sub_self] using ((il.trans ir).comp_sub_left 1).symm
  · rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp el),
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp er),
      intervalIntegral.integral_add_adjacent_intervals il ir]
    symm
    change (∫ t in Ioc (0:ℝ) 1, splitInfo F S (1-t)) = _
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (splitInfo F S) 1,sub_self,sub_zero]

end Info

open Info in
theorem information (hfirst : FirstOffer) (h : F.base) (hp : F.standard)
    (hu : MonotoneOn F.plan.U (Icc 0 1)) : Information F (finite h).toFinset := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have hr := regular_plan h hp
  have hi := diff_int h hr
  obtain ⟨hl,he⟩ := parts h hp hu rfl
  rw [Information,he,gain_eq h hr]
  apply integral_mono_ae hl hi.integral_prod_left
  have ht : ∀ᵐ t ∂uniform, t ∈ Ico (0:ℝ) 1 := by
    rw [uniform,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Ico_self ht
  filter_upwards [ht,good_ae h,hi.prod_right_ae] with t ht hg hi
  exact conditional hfirst h hp hu (finite h).coe_toFinset ht hg hi

end Sharp.Fixed.Gain
