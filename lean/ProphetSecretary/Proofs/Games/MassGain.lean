module

public import ProphetSecretary.Proofs.Games.MassGainCount
public import ProphetSecretary.Proofs.Games.MassSuccess
import all ProphetSecretary.Proofs.Games.TrialFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game
variable {E : Normal} {G : Game} {V x z q s t : ℝ} {j : ℕ}

/-! cap.tex:355–379. The coupled path from conditional survival
gives the same pending set as a fresh sample. On the event of virtual
expiry of the original path, the coupled path reaches the trial.
Multiply this event by the gain of the fresh sample. -/

theorem gain_survival (h : G.bounded V) (hb : G.bonus = 0)
    (j : ℕ) (x : ℝ) (ht : t ∈ Ioc 0 1) :
    G.α j * (∫ w, pos (x-G.W j t w) ∂G.sample) ≤
      ∫ w, if G.H j t w then pos (x-G.W j t w) else 0 ∂G.sample := by
  have := sample_prob h
  let g (w : Sample) := pos (x-G.W j t w)
  let f (w : Sample) := if G.H j t w then g w else 0
  have hm (r : ℝ) : MeasurableSet {w | G.H j r w} :=
    measurable_prodMk_right (measurableSet_setOfPred.mpr (measurable_H h hb j))
  have hg : Measurable g :=
    (measurable_const.sub (Restore.W_meas_at h hb j (Ioc_subset_Icc_self ht))).max measurable_const
  have hi : Integrable g G.sample := by
    refine Integrable.of_bound hg.aestronglyMeasurable |x| (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ g w from le_max_right _ _)]
    exact max_le ((sub_le_self _ (W_nonneg h hb j w (Ioc_subset_Icc_self ht))).trans
      (le_abs_self x)) (abs_nonneg x)
  have hf : Measurable f := hg.ite (hm t) measurable_const
  have hj : Integrable f G.sample := hi.indicator (hm t)
  let R := {w | G.H j 1 w}
  let U := (Prod.fst : Sample × Sample → Sample) ⁻¹' R
  let k := U.indicator (fun z => g z.2)
  have hk : Integrable k (G.sample.prod G.sample) :=
    (hi.comp_snd _).indicator (measurable_fst (hm 1))
  have he : (∫ z, k z ∂G.sample.prod G.sample) = G.α j * (∫ w, g w ∂G.sample) := by
    rw [integral_prod _ hk,Game.α,prob,← smul_eq_mul,← setIntegral_const,
      ← integral_indicator (hm 1)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : G.H j 1 w <;> simp [k,U,R,hw]
  have mp := Survival.path_map h ht
  change G.α j * (∫ w, g w ∂G.sample) ≤ ∫ w, f w ∂G.sample
  rw [← he,← integral_pull mp hf]
  refine integral_mono_ae hk ((mp.integrable_comp hf.aestronglyMeasurable).mpr hj) ?_
  filter_upwards [(measurePreserving_fst (ν:=G.sample)).quasiMeasurePreserving.ae
    (times_ae h)] with z hz
  change k z ≤ f (Survival.path t z)
  by_cases hw : G.H j 1 z.1
  · have hs : (G.without j).pending (Survival.path t z) t = (G.without j).pending z.2 t := by
      ext i
      have hh := congrFun (Survival.pending_path hz ht j z.2) i
      rw [observedPending,observedPending,decide_eq_decide] at hh
      exact hh
    unfold f k
    rw [ite_eq_left (Survival.path_reaches h ht hz z.2 j hw),
      indicator_of_mem (show z ∈ U from hw)]
    simp only [g,W,hs,le_refl]
  unfold f k
  rw [indicator_of_notMem (show z ∉ U from hw)]
  split
  · exact le_max_right _ _
  exact le_rfl

theorem gain_at (h : E.valid) (j : ℕ) (ht : t ∈ Ioc 0 1) :
    let k := Γ E.G.V (E.qExcept j)
    E.G.α j * (t*pos (E.a-k*(1-t))) ≤
      ∫ w, if E.G.H j t w then pos (E.a-E.G.W j t w) else 0 ∂E.G.sample := by
  intro k
  let F := E.ordinary.without j
  have hb := h.2.2.2.1
  have h0 := h.1.1.2.1
  have hf : F.bounded E.G.V := bounded_without (bounded_without hb 1) j
  have := show IsFiniteMeasure F.ν from ⟨(First.stream_pos
    (show E.G.finiteUnit from ⟨h.1.1,h.2.1,h.2.2.1⟩)).1⟩
  have hp : 0 < E.qExcept j := h.2.2.2.2.2.2.2.2.2.2.1.1.trans_le (Contact.q_le h j)
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩
  have ht' := clock_average hb h0 h.2.2.2.2.2.2.2.1 j E.a hs
  rw [joint_average hb h0 j E.a hs,sub_sub_cancel] at ht'
  refine le_trans ?_ (gain_survival hb h0 j E.a ht)
  have hw := price_gain hf h0 h.2.1 hp (qExcept_eq h j) E.a hs
  rw [sub_sub_cancel] at hw
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw ht.1.le).trans ht')
    measureReal_nonneg


theorem gain (h : E.valid) (_hj : j ∈ E.ordinary.indices) :
    E.G.α j * I E.a E.G.V (E.qExcept j) ≤ E.G.A j E.a := by
  have hb := h.2.2.2.1
  have h0 := h.1.1.2.1
  have := sample_prob hb
  let k := Γ E.G.V (E.qExcept j)
  let f (s : ℝ) := (1-s) * pos (E.a-k*s)
  let g (v : ℝ) := pos (E.a-v)
  have he : I E.a E.G.V (E.qExcept j) = ∫ t, t*pos (E.a-k*(1-t)) ∂uniform := by
    have hu := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
    rw [sub_self,sub_zero] at hu
    change (∫ s in (0:ℝ)..1, f s) = _
    rw [← hu,intervalIntegral.integral_of_le zero_le_one]
    simp only [f,sub_sub_cancel,uniform]
  have hi : Integrable (Trial.due E.G E.G j g) (E.G.sample.prod uniform) := by
    refine Trial.due_int hb hb h0 hb h0 j (by unfold g pos;fun_prop) (K:=|E.a|) ?_
    intro v hv
    rw [abs_of_nonneg (show 0 ≤ g v from le_max_right _ _)]
    exact max_le ((sub_le_self _ hv).trans (le_abs_self E.a)) (abs_nonneg _)
  have ha : E.G.A j E.a =
      ∫ t, ∫ w, Trial.due E.G E.G j g (w,t) ∂E.G.sample ∂uniform := by
    rw [← integral_prod_symm _ hi,integral_prod _ hi,← Trial.as_due]
    simp only [A,Trial.pay,intervalIntegral.integral_of_le zero_le_one,
      uniform,ind,ite_mul,one_mul,zero_mul,g]
  rw [ha,he,← integral_const_mul]
  have hf : IntervalIntegrable (fun t => t*pos (E.a-k*(1-t))) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold pos;fun_prop) _ _
  refine integral_mono_ae (hf.1.integrable.const_mul _) hi.integral_prod_right ?_
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with t ht
  simp only [Trial.due,E.G.W_clamp j _ (Ioc_subset_Icc_self ht),g]
  exact gain_at h j ht

end Sharp.PS.Mass

