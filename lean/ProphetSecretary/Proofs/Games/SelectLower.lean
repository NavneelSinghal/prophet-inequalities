module

public import ProphetSecretary.Proofs.Games.SelectLowerCount
public import ProphetSecretary.Proofs.Games.TrialMeas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Select
open Game


/- The expiry paths reach every trial time. At each such time multiply
their indicator by x. This is bounded by x times the acceptance indicator
plus the continuation price. Integrating gives the Markov estimate in
at.tex:932–970. -/

variable {G : Game} {B x z t : ℝ}

theorem expiry_reaches (h : G.bounded B) (hl : G.Legal G.optimal) :
    ∀ᵐ w ∂G.sample, G.picked w = expiry → ∀ t, G.H 0 t w := by
  have := sample_prob h
  obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod hl.2.2).exists
  filter_upwards [hu,times_distinct h,times_ae h] with w hw hd ht hE t
  unfold H
  simp only [true_or,sep_true]
  intro e he
  let A := eligible G.optimal 0 (G.events w)
  have he' : e ∈ A := he
  obtain ⟨a,ha⟩ := hw ⟨e,he'⟩
  have hp : G.picked w = a := Slots.first_eq_of_inj
    (hd.mono (show A ⊆ G.events w from fun _ h => h.1)) ha
  have htime := (ht a ha.1.1).2
  rw [← hp,hE] at htime
  norm_num [expiry] at htime

private def takes (G : Game) (x t : ℝ) (w : Sample) :=
  ind (G.H 0 t w ∧ G.W 0 (max 0 (min 1 t)) w < x)

private theorem takes_int (h : G.bounded B) (hb : G.bonus = 0) (x : ℝ) :
    Integrable (fun z : Sample × ℝ => takes G x z.2 z.1) (G.sample.prod uniform) := by
  have := sample_prob h
  refine Integrable.of_bound ?_ 1 (.of_forall fun z => ?_)
  · exact (Measurable.ite ((measurableSet_setOfPred.mpr (measurable_H h hb 0)).inter
      (measurableSet_lt (measurable_W h hb 0) measurable_const))
      measurable_const measurable_const).aestronglyMeasurable
  · unfold takes ind; split <;> simp

private theorem takes_mean (h : G.bounded B) (hb : G.bonus = 0) (hl : G.Legal G.optimal)
    (hx : 0 < x) (hz : 0 < z) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Integrable (takes G x t) G.sample) :
    x*G.expiryProb ≤ x * (∫ w, takes G x t w ∂G.sample) +
      ((1-t)*(G.J+B*G.count z)+z) := by
  have := sample_prob h
  let A := {w | G.picked w = expiry}
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  have ha : MeasurableSet A := measurableSet_eq_fun hm measurable_const
  have hf (w : Sample) : (future G t w).bounded B :=
    bounded_subset h _ ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩
  obtain ⟨hc,he⟩ := future_count h hz ht
  let d := fun w => (future G t w).count z
  have hu : (∫ w, x * A.indicator (fun _ => (1:ℝ)) w ∂G.sample) ≤
      ∫ w, x * takes G x t w + ((1-t)*G.J+z+B*d w) ∂G.sample := by
    refine integral_mono_ae (((integrable_const _).indicator ha).const_mul _)
      ((hi.const_mul _).add ((integrable_const _).add (hc.const_mul _))) ?_
    filter_upwards [expiry_reaches h hl] with w hw
    have hu : 0 ≤ (1-t)*G.J + z + B*d w :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h.2.1) hz.le)
        (mul_nonneg h.1 measureReal_nonneg)
    change x * A.indicator (fun _ => (1:ℝ)) w ≤ x*takes G x t w + ((1-t)*G.J+z+B*d w)
    by_cases hw' : G.picked w = expiry
    · rw [indicator_of_mem (show w ∈ A from hw'),mul_one,takes,ind,G.W_clamp _ _ ht,
        and_iff_right (hw hw' t)]
      split
      · rw [mul_one]
        exact le_add_of_nonneg_right hu
      next hv =>
        rw [mul_zero,zero_add]
        have hv' : x ≤ (future G t w).V := by
          simpa [future,W,without,pending,Game.v] using le_of_not_gt hv
        exact hv'.trans (V_upper (hf w) hb hz)
    · rw [indicator_of_notMem (show w ∉ A from hw'),mul_zero]
      exact add_nonneg (mul_nonneg hx.le (by unfold takes ind; split <;> simp)) hu
  have hd : Integrable (fun w => (1-t)*G.J+z+B*d w) G.sample :=
    (integrable_const _).add (hc.const_mul _)
  rw [integral_const_mul,integral_indicator_const _ ha,smul_eq_mul,mul_one,
    integral_add (hi.const_mul _) hd,
    integral_const_mul,integral_add (integrable_const _) (Integrable.const_mul (show Integrable d G.sample from hc) B),
    integral_const,probReal_univ,one_smul,integral_const_mul] at hu
  unfold d at hu
  rw [he] at hu
  refine hu.trans_eq ?_
  ring

theorem lower (h : G.Extremal) (hb : G.bounded B) (hc : 0 < 1-c)
    (he : G.expiryProb = 1-c) (x : ℝ) (hx : 0 < x) :
    (1-c)/2 * min 1 ((1-c)*x / (4*(G.J+B*G.count ((1-c)*x/4)))) ≤ G.R 0 x := by
  have := sample_prob hb
  have h0 := h.1.2.1
  have hl := Cut.legal_opt hb h0 h.2.1
  let z := (1-c)*x/4
  let C := G.J+B*G.count z
  have hz : 0 < z := by unfold z; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg h.2.1 (mul_nonneg hb.1 measureReal_nonneg)
  let a := min 1 ((1-c)*x/(4*C))
  let I := Ioc (1-a) 1
  have ha : a ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩
  have hI : I ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc (sub_nonneg.mpr ha.2) le_rfl
  have hi := takes_int hb h0 x
  have hR : G.R 0 x = ∫ t, ∫ w, takes G x t w ∂G.sample ∂uniform := by
    rw [← integral_prod_symm (fun z : Sample × ℝ => takes G x z.2 z.1) hi,
      integral_prod _ hi,Game.R]
    apply integral_congr_ae
    filter_upwards with w
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [takes,G.W_clamp _ _ (Ioc_subset_Icc_self ht)]
  have heq : (∫ t, I.indicator (fun _ => (1-c)/2) t ∂uniform) = (1-c)/2*a := by
    rw [integral_indicator_const _ (show MeasurableSet I from measurableSet_Ioc),
      uniform,measureReal_restrict_apply measurableSet_Ioc,inter_eq_left.mpr hI,
      Real.volume_real_Ioc_of_le (sub_le_self _ ha.1),smul_eq_mul,sub_sub_cancel,mul_comm]
  rw [hR]
  refine heq.ge.trans (integral_mono_ae
    ((integrable_const _).indicator measurableSet_Ioc) hi.integral_prod_right ?_)
  filter_upwards [hi.prod_left_ae] with t ht
  by_cases ht' : t ∈ I
  · rw [indicator_of_mem ht']
    have hv := takes_mean hb h0 hl hx hz (Ioc_subset_Icc_self (hI ht')) ht
    rw [he] at hv
    have ht₀ : 1-t ≤ a := by linarith only [ht'.1]
    have hn : (1-t)*(4*C) ≤ (1-c)*x :=
      (le_div_iff₀ (by positivity)).mp (ht₀.trans (min_le_right _ _))
    apply le_of_mul_le_mul_left _ hx
    unfold C at hn
    unfold z at hv hn
    linarith only [hv,hn]
  · rw [indicator_of_notMem ht']
    exact integral_nonneg fun _ => by unfold takes ind; split <;> simp

end Sharp.PS.Select
