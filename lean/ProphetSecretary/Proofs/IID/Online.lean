module

public import ProphetSecretary.Proofs.IID.Prophet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Ranked

open Cloud

variable {I : Ranked} {r : Policy}

theorem accept_unit (I : Ranked) (r : Policy) (p : Point) :
    I.acceptProb r none p ∈ Icc (0:ℝ) 1 := by
  rw [← density_real]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using I.density_le r none p)⟩

theorem accept_norm (I : Ranked) (r : Policy) (p : Point) :
    ‖I.acceptProb r none p‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (I.accept_unit r p).1]
  exact (I.accept_unit r p).2

theorem ℓ_uniform (I : Ranked) (r : Policy) (v : ℝ) :
    I.ℓ r v = ∫ t, I.acceptProb r none (t,v) ∂uniform :=
  intervalIntegral.integral_of_le zero_le_one

theorem ℓ_unit (hr : I.legal r) (v : ℝ) : I.ℓ r v ∈ Icc (0:ℝ) 1 := by
  rw [ℓ_uniform]
  have hi : Integrable (fun t => I.acceptProb r none (t,v)) uniform :=
    Integrable.of_bound ((measurable_accept hr none).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (.of_forall fun _ => I.accept_norm _ _)
  refine ⟨integral_nonneg (fun _ => (I.accept_unit _ _).1),?_⟩
  simpa using integral_mono hi (integrable_const 1) (fun _ => (I.accept_unit _ _).2)

theorem ℓ_integrable (hr : I.legal r) : Integrable (I.ℓ r) I.ranks := by
  have hi : Integrable (I.acceptProb r none) (uniform.prod I.ranks) :=
    Integrable.of_bound (measurable_accept hr none).aestronglyMeasurable 1
      (.of_forall (I.accept_norm r))
  rw [funext (I.ℓ_uniform r)]
  exact hi.integral_prod_right

theorem ℓ_weight_integrable (hr : I.legal r) :
    Integrable (fun v => I.ℓ r v * I.x v) I.ranks := by
  apply (show Integrable I.x I.ranks from I.finite).bdd_mul
    (ℓ_integrable hr).aestronglyMeasurable (c:=1)
  exact .of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ℓ_unit hr v).1]
    exact (ℓ_unit hr v).2

def box (v : ℝ) := Icc (0:ℝ) 1 ×ˢ Icc 0 v

theorem box_meas (v : ℝ) : MeasurableSet (box v) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem box_measure (v : ℝ) :
    (volume : Measure Point).restrict (box v) =
    uniform.prod (volume.restrict (Ioo 0 v)) := by
  unfold uniform box
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.prod_restrict]
  rfl

theorem cumulative (hr : I.legal r) {v : ℝ} (hv : v ≤ I.rate) :
    I.L r v = ∫ z in Ioo 0 v, I.ℓ r z ∂I.ranks := by
  have ha : box v ⊆ box I.rate := prod_mono_right (Icc_subset_Icc_right hv)
  have he := insertion_prob hr (box_meas v) ha none
  have hi : Integrable (I.acceptProb r none) (uniform.prod (volume.restrict (Ioo 0 v))) :=
    Integrable.of_bound (measurable_accept hr none).aestronglyMeasurable 1
      (.of_forall (I.accept_norm r))
  rw [box_measure, integral_prod_symm _ hi] at he
  rw [I.restrict_ranks hv, funext (I.ℓ_uniform r)]
  exact he

theorem cumulative_total (hr : I.legal r) :
    I.L r I.rate = ∫ z, I.ℓ r z ∂I.ranks := by
  rw [cumulative hr le_rfl, Measure.restrict_eq_self_of_ae_mem I.ranks_ae]

theorem accept_weight_integrable (hr : I.legal r) :
    Integrable (fun p : Point => I.acceptProb r none p * I.x p.2) (uniform.prod I.ranks) :=
  ((show Integrable I.x I.ranks from I.finite).comp_snd uniform).bdd_mul
    (measurable_accept hr none).aestronglyMeasurable (.of_forall (I.accept_norm r))

theorem selected_reward (hr : I.legal r) :
    (∫ z in I.selected r (box I.rate), I.x (amount (I.chosen r z)) ∂I.draws none) =
      ∫ v, I.ℓ r v * I.x v ∂I.ranks := by
  have he := selected_integral hr (box_meas I.rate) (Subset.refl _) none
    (fun p => I.x p.2) (I.measurable.comp measurable_snd)
  rw [box_measure, ← show I.ranks = volume.restrict (Ioo 0 I.rate) from rfl] at he
  simp_rw [mul_comm (I.x _)] at he
  rw [integral_prod_symm _ (accept_weight_integrable hr)] at he
  simp_rw [integral_mul_const, ← ℓ_uniform] at he
  exact he


theorem selected_reward_int (hr : I.legal r) :
    IntegrableOn (fun z => I.x (amount (I.chosen r z))) (I.selected r (box I.rate))
      (I.draws none) := by
  have he := selected_map hr (box_meas I.rate) (Subset.refl _) none
  rw [box_measure, ← show I.ranks = volume.restrict (Ioo 0 I.rate) from rfl] at he
  let f := fun p : Point => I.x p.2
  have hf : Measurable f := I.measurable.comp measurable_snd
  apply (integrable_map_measure (g:=f) hf.aestronglyMeasurable
    (measurable_point.comp hr.1).aemeasurable).mp
  rw [he, integrable_withDensity_iff_integrable_smul' (measurable_density hr none)
    (.of_forall fun p => lt_of_le_of_lt (I.density_le _ _ p) ENNReal.one_lt_top)]
  simp only [smul_eq_mul, density_real]
  exact accept_weight_integrable hr

theorem in_box (I : Ranked) :
    ∀ᵐ z ∂I.draws none, ∀ i, z.2.2.2 i ∈ box I.rate := by
  refine ae_all_iff.mpr fun i => ?_
  have hi : ∀ᵐ p ∂uniform.prod (normalize I.ranks), p ∈ box I.rate := by
    have hu : ∀ᵐ x ∂uniform, x ∈ Icc (0:ℝ) 1 :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => ⟨hx.1.le, hx.2⟩)
    have hv : ∀ᵐ v ∂normalize I.ranks, v ∈ Icc (0:ℝ) I.rate :=
      Game.normalized_ae (I.ranks_ae.mono fun _ hv => ⟨hv.1.le,hv.2.le⟩) ⟨le_rfl,I.hr.le⟩
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hu,
      measurePreserving_snd.quasiMeasurePreserving.ae hv] with p hp hq
    exact ⟨hp,hq⟩
  have hb : ∀ᵐ b ∂batchLaw I.ranks, b.2 i ∈ box I.rate :=
    measurePreserving_snd.quasiMeasurePreserving.ae
      ((measurePreserving_eval_infinitePi (fun _ => uniform.prod (normalize I.ranks)) i).quasiMeasurePreserving.ae hi)
  unfold draws
  exact measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_snd.quasiMeasurePreserving.ae hb)

def constant_event (I : Ranked) (r : Policy) := {z | source (I.chosen r z) = 1}
def miss_event (I : Ranked) (r : Policy) := {z | I.chosen r z = expiry}

theorem measurable_constant (hr : I.legal r) : MeasurableSet (I.constant_event r) :=
  hr.1.snd.fst (measurableSet_singleton _)

theorem measurable_miss (hr : I.legal r) : MeasurableSet (I.miss_event r) :=
  hr.1 (measurableSet_singleton _)

theorem partition (I : Ranked) (r : Policy) :
    (I.miss_event r)ᶜ =ᵐ[I.draws none] I.constant_event r ∪ I.selected r (box I.rate) := by
  filter_upwards [I.in_box] with z hz
  change I.chosen r z ≠ expiry ↔ source (I.chosen r z) = 1 ∨ inside (box I.rate) (I.chosen r z)
  constructor
  · intro hn
    rcases chosen_mem I r z hn with hd | ⟨p,⟨i,_,rfl⟩,hp⟩
    · left; rw [hd]; rfl
    · right
      refine ⟨hn, ?_, ?_⟩
      · rw [← hp]; rfl
      · rw [← hp]; exact hz i
  · rintro (hc | hs)
    · intro he
      rw [he] at hc
      contradiction
    · exact hs.1

theorem total_ℓ (hr : I.legal r) :
    1 - I.miss r = I.β r + ∫ z, I.ℓ r z ∂I.ranks := by
  rw [← cumulative_total hr]
  change 1 - (I.draws none).real (I.miss_event r) =
    (I.draws none).real (I.constant_event r) + (I.draws none).real (I.selected r (box I.rate))
  have hd : Disjoint (I.constant_event r) (I.selected r (box I.rate)) := by
    rw [Set.disjoint_left]
    intro z h h'
    exact one_ne_zero ((show source (I.chosen r z) = 1 from h).symm.trans h'.2.1)
  rw [← probReal_compl_eq_one_sub (measurable_miss hr),
    measureReal_congr (I.partition r), measureReal_union hd (measurable_selected hr (box_meas _))]

/-- Selection-density identity of preliminaries.tex:130–137. -/
theorem earn_eq (hr : I.legal r) :
    I.earn r = I.β r * I.d + ∫ v, I.ℓ r v * I.x v ∂I.ranks := by
  have hA := measurable_selected hr (box_meas I.rate)
  have hc := measurable_constant hr
  rw [← selected_reward hr]
  change _ = (I.draws none).real (I.constant_event r) • I.d + _
  rw [← integral_indicator_const I.d hc, ← integral_indicator hA,
    ← integral_add ((integrable_const I.d).indicator hc)
      ((integrable_indicator_iff hA).mpr (selected_reward_int hr))]
  apply integral_congr_ae
  filter_upwards [I.partition r] with z hz
  change I.chosen r z ≠ expiry ↔ z ∈ I.constant_event r ∨ z ∈ I.selected r (box I.rate) at hz
  by_cases h : I.chosen r z = expiry
  · have hh := not_or.mp (mt hz.mpr (not_not.mpr h))
    simp [h, indicator_of_notMem hh.1, indicator_of_notMem hh.2]
  · rcases hz.mp h with hc' | h'
    · have hnot : z ∉ I.selected r (box I.rate) :=
        fun h' => one_ne_zero ((show source (I.chosen r z) = 1 from hc').symm.trans h'.2.1)
      simp [h, show source (I.chosen r z) = 1 from hc', indicator_of_mem hc', indicator_of_notMem hnot]
    · have hnot : source (I.chosen r z) ≠ 1 := fun hh => one_ne_zero (hh.symm.trans h'.2.1)
      simp [h, hnot, indicator_of_mem h', indicator_of_notMem
        (show z ∉ I.constant_event r from hnot)]


theorem mass_formula (hr : I.legal r) {g : ℝ} (l : ℝ → ℝ)
    (he : l =ᵐ[I.ranks] I.ℓ r) (hb : I.β r = g*exp (-I.rate))
    (hm : ∀ v ∈ Icc 0 I.rate, l 0-l v = g*(1-exp (-v))) :
    I.earn r = g*I.game.P + (1-g-I.miss r)/I.rate * (∫ v, I.x v ∂I.ranks) ∧
    (I.miss r ≤ 1-g → g*I.game.P ≤ I.earn r) := by
  let R := l 0 - g
  have hh : I.ℓ r =ᵐ[I.ranks] (fun v => g*win v + R) := by
    filter_upwards [he,I.ranks_ae] with v hv h
    rw [← hv]
    unfold win R
    linarith [hm v ⟨h.1.le,h.2.le⟩]
  have hmass := total_ℓ hr
  rw [hb, integral_congr_ae hh, integral_add (I.win_integrable.const_mul g) (integrable_const R),
    integral_const_mul, I.win_total, integral_const, I.ranks_total, smul_eq_mul] at hmass
  have hR : (1-g-I.miss r)/I.rate = R := (div_eq_iff I.hr.ne').mpr (by linarith)
  have heq : I.earn r = g*I.game.P + R * (∫ v, I.x v ∂I.ranks) := by
    have hh' : (fun v => I.ℓ r v * I.x v) =ᵐ[I.ranks]
        (fun v => g*(win v * I.x v) + R*I.x v) := by
      filter_upwards [hh] with v hv
      rw [hv]
      ring
    rw [earn_eq hr, hb, I.prophet_value, integral_congr_ae hh',
      integral_add (I.win_weight_integrable.const_mul g) (I.finite.const_mul R),
      integral_const_mul, integral_const_mul]
    ring
  refine ⟨hR.symm ▸ heq, fun hm' => ?_⟩
  rw [heq, ← hR]
  exact le_add_of_nonneg_right <| mul_nonneg (div_nonneg (sub_nonneg.mpr hm') I.hr.le)
    (integral_nonneg_of_ae (I.higher.mono fun _ hv => I.hd.trans hv.le))

end Sharp.IID.Ranked

