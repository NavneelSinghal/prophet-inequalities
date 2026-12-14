module

public import ProphetSecretary.Proofs.Prices.AreaMass
public import ProphetSecretary.Proofs.Prices.AreaLipReach
public import ProphetSecretary.Proofs.Trials
import Mathlib.Tactic.Ring

/-! A uniform first-offer cutoff forces acceptance at the lowest mark
of the distinguished label whenever no positive ordinary offer came earlier. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed
open Game PS Prices.Area

variable {E : Normal} {s b : ℝ}

private theorem raw_below (h : E.valid) {S : Set ℕ} (hS : S ⊆ E.ordinary.active)
    (hs : s ∈ Ioc (0:ℝ) 1) (hB : E.B S s < E.d) : E.G.v S s < E.d := by
  have ha : S ⊆ E.G.active := fun _ hi => (hS hi).1
  have hl := fun i hi => Cutoff.labels h i (hS hi)
  obtain ⟨hw,hv⟩ := first_offer E (Cutoff.unit h) S ha s hs
    (d_pos h).le (Cutoff.marks h) hl
  have hp := (First.generating_bounds (Cutoff.unit h) ha hs hl ⟨zero_le_one,le_rfl⟩).1
  have hn := hw.trans_lt (mul_neg_of_pos_of_neg
    (inv_pos.mpr (zero_lt_one.trans_le hp)) (sub_neg.mpr hB))
  have he : 0 < pos (E.d - (E.G.subset S s).V) := by
    rw [hv]
    exact lt_of_lt_of_le (sub_pos.mpr (sub_neg.mp hn)) (le_max_left _ _)
  exact sub_pos.mp ((lt_max_iff.mp he).resolve_right (lt_irrefl _))

private theorem raw_survive (h : E.valid) (hs : s ∈ Icc (0:ℝ) 1) :
    E.q * exp (E.rate*s) ≤ E.G.sample.real {w | E.G.H 1 (1-s) w} := by
  have hb := bound h
  have := sample_prob hb
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hr := reach_lower h (Subset.refl E.ordinary.active) ⟨zero_le_one,le_rfl⟩ ht
  have he : E.G.subset E.ordinary.active 1 = E.ordinary := by
    have hc : E.G.active ∩ E.ordinary.active = E.ordinary.active :=
      inter_eq_self_of_subset_right (fun _ hi => hi.1)
    simp only [Game.subset,hc,one_mul,ENNReal.ofReal_one,one_smul]
    rfl
  dsimp only at hr
  rw [he,show -E.rate*(1-s) = log E.q + E.rate*s by unfold Normal.rate; ring,
    exp_add,exp_log (q_range h).1] at hr
  apply hr.trans
  rw [← (project h).measureReal_preimage (First.reach_meas E.ordinary (1-s)).nullMeasurableSet]
  refine measureReal_mono ?_
  intro w hw e hel
  apply hw e
  · rcases hel.1.1 with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
    · have hio : i ∈ E.ordinary.active := ⟨hi,hel.1.2.resolve_left one_ne_zero⟩
      exact Or.inl ⟨i,hio,by simp [Pending.project,Pending.mark,hio]⟩
    exact Or.inr ⟨p,hp,rfl⟩
  have hu : remaining e ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  exact lt_of_le_of_lt (le_trans
    (add_nonneg (mul_nonneg hu.1 hb.2.1) h.1.1.2.1.ge)
    (wait_le_V (bounded_subset hb _ hu))) hel.2

private def takes (E : Normal) (z : Sample × ℝ) :=
  ind (E.G.H 1 z.2 z.1 ∧ E.G.W 1 (max 0 (min 1 z.2)) z.1 < E.d)

private theorem takes_meas (h : E.valid) : Measurable (takes E) :=
  Measurable.ite ((measurableSet_setOfPred.mpr (measurable_H (bound h) h.1.1.2.1 1)).inter
    (measurableSet_lt (measurable_W (bound h) h.1.1.2.1 1) measurable_const))
    measurable_const measurable_const

private def takeProb (E : Normal) (t : ℝ) := ∫ w, takes E (w,t) ∂E.G.sample

private theorem takeProb_eq (h : E.valid) :
    IntervalIntegrable (takeProb E) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, takeProb E t) = c * E.q := by
  have := sample_prob (bound h)
  have hi : Integrable (takes E) (E.G.sample.prod uniform) := by
    refine Integrable.of_bound (takes_meas h).aestronglyMeasurable 1 (.of_forall fun z => ?_)
    unfold takes ind
    split <;> simp
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi.integral_prod_right,?_⟩
  rw [← R_d h,intervalIntegral.integral_of_le zero_le_one]
  change (∫ t, ∫ w, takes E (w,t) ∂E.G.sample ∂uniform) = _
  rw [← integral_prod_symm _ hi,integral_prod _ hi,R]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [takes,W_clamp _ _ _ (Ioc_subset_Icc_self ht)]


theorem raw_reach (h : E.valid) (hb : b ∈ Ioc (0:ℝ) 1)
    (hB : ∀ S ⊆ E.ordinary.active, ∀ s ∈ Ioc (0:ℝ) b, E.B S s < E.d) :
    E.q * (exp (E.rate*b)-1)/E.rate ≤ c * E.q := by
  have := sample_prob (bound h)
  have hr : 0 < E.rate := neg_pos.mpr (log_neg (q_range h).1 (q_range h).2)
  obtain ⟨hi,he⟩ := takeProb_eq h
  have hp := hi.comp_sub_left 1
  rw [sub_self,sub_zero] at hp
  have hl := hp.symm
  have hnn : ∀ s, 0 ≤ takeProb E (1-s) := by
    intro s
    apply integral_nonneg
    intro w
    change (0:ℝ) ≤ takes E (w,1-s)
    unfold takes ind
    split <;> simp
  calc
    _ = ∫ s in (0:ℝ)..b, E.q * exp (E.rate*s) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left exp hr.ne',
        mul_zero,integral_exp,exp_zero,smul_eq_mul,div_eq_mul_inv]
      ring
    _ ≤ ∫ s in (0:ℝ)..b, takeProb E (1-s) := by
      have hh := hl.mono_set (show uIcc (0:ℝ) b ⊆ uIcc 0 1 by
        rw [uIcc_of_le hb.1.le,uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hb.2)
      apply intervalIntegral.integral_mono_on_of_le_Ioo hb.1.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) hh
      intro s hs
      have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans hb.2⟩
      have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs'.2,sub_le_self _ hs.1.le⟩
      apply (raw_survive h (Ioc_subset_Icc_self hs')).trans
      have hm : MeasurableSet {w | E.G.H 1 (1-s) w} :=
        measurableSet_setOfPred.mpr ((measurable_H (bound h) h.1.1.2.1 1).comp
          (measurable_prodMk_right (y := 1-s)))
      rw [← integral_indicator_one hm,takeProb]
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards with w
      have hS : E.ordinary.pending w (1-s) ⊆ E.ordinary.active := fun _ hi => hi.1
      have hw : E.G.W 1 (1-s) w < E.d := by
        rw [W,sub_sub_cancel]
        exact raw_below h hS hs' (hB _ hS s ⟨hs.1,hs.2.le⟩)
      simp [takes,W_clamp _ _ _ ht,hw,ind,indicator]
    _ ≤ ∫ s in (0:ℝ)..1, takeProb E (1-s) :=
      intervalIntegral.integral_mono_interval le_rfl hb.1.le hb.2 (.of_forall hnn) hl
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,he]

end Sharp.Fixed
