module

import all ProphetSecretary.Proofs.Games.MomentWait
public import ProphetSecretary.Proofs.Prices.EarlyData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The loss conditional on the distinguished clock being pending, ran.tex
1051–1059, 1087–1094. A label with remaining horizon s can always be held
to its own clock, which has mean delay s/2. If an ordinary arrival is
accepted, subtract its reward and charge its positive loss. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS PS.Flow
variable {G : Game} {B b s d p q v C : ℝ} {μ : Law} {f : ℝ → ℝ → ℝ}

private theorem hold (hg : G.bounded B) (hz : G.bonus = 0) (ha : 0 ∈ G.active) :
    (∫ y, y ∂G.law 0) + G.J/2 ≤ G.V := by
  have := sample_prob hg
  have hd := (hg.2.2.1 0 ha).1
  have := hd.1
  have hplay (z : ℝ × Sample) :
      G.play Moment.takeD z = ((z.2.1 0).1,1,(z.2.1 0).2) := by
    change first (G.candidates Moment.takeD z) = _
    rw [Moment.candidates_D ha]
    exact Slots.first_eq_of_inj (injOn_singleton _ _) ⟨rfl,fun _ hb =>
      (congrArg Prod.fst (mem_singleton_iff.mp hb)).symm.le⟩
  let k := fun z : ℝ × ℝ => z.2 + G.J*z.1
  have hp := (label_marginal hg 0 ha).comp (measurePreserving_snd (μ := uniform))
  have hi : Integrable id uniform := continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : (∫ t, t ∂uniform) = 1/2 := by
    rw [uniform,← intervalIntegral.integral_of_le zero_le_one]
    norm_num [integral_id]
  have hk : (∫ z, k z ∂uniform.prod (G.law 0)) = (∫ y, y ∂G.law 0) + G.J/2 := by
    have hu : Integrable (fun z : ℝ × ℝ => z.1) (uniform.prod (G.law 0)) := hi.comp_fst _
    have hv : Integrable (fun z : ℝ × ℝ => z.2) (uniform.prod (G.law 0)) := hd.2.2.comp_snd _
    unfold k
    rw [integral_add hv (hu.const_mul _),integral_const_mul,
      integral_fun_snd (fun y => y), integral_fun_fst (fun t => t),
      probReal_univ,probReal_univ,one_smul,one_smul,hm]
    ring
  refine le_trans (le_of_eq ?_) (value_le_V hg (Moment.legal_D ha))
  have hk' : Measurable k := by unfold k; fun_prop
  rw [← hk,← integral_pull hp hk',value]
  have ht := (measurePreserving_fst.comp hp).quasiMeasurePreserving.ae
    (show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc)
  apply integral_congr_ae
  filter_upwards [ht] with z h
  change (z.2.1 0).1 ∈ Ioc (0:ℝ) 1 at h
  simp [hplay,score,hz,amount,elapsed,min_eq_right h.2,k]

theorem price_ge (hg : G.bounded B) (hz : G.bonus = 0) (hJ : G.J = 1)
    (hi : 0 ∈ G.active) (S : State) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ y, y ∂G.law 0) + s/2 ≤ continuation G (Trial.plus 1 S) s := by
  have he := hold (bounded_subset hg (Trial.plus 1 S) hs) hz ⟨hi,Finset.mem_insert_self _ _⟩
  change (∫ y, y ∂G.law 0) + s * G.J / 2 ≤ _ at he
  rwa [hJ,mul_one] at he

def Covers (f : ℝ → ℝ → ℝ) (b d p q : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ y, d+s/2 < y → p + q*(b+s/2-y) ≤ f s y

def miss (b p q s : ℝ) := p + q*(b+s/2)

theorem mark [IsFiniteMeasure μ] (hi : Integrable id μ) (hn : ∀ᵐ y ∂μ, 0 ≤ y)
    (hf : Smooth f) (hl : Covers f b d p q) (hs : s ∈ Icc (0:ℝ) 1)
    (hv : d+s/2 ≤ v) (hc : 0 ≤ C) :
    μ.real univ * (s * miss b p q s - C) - s*q*Trial.totalGain μ v -
      s*(∫ y, f s y ∂μ) ≤
      ∫ y, if y ≤ v then s*miss b p q s - s*q*v - C else 0 ∂μ := by
  obtain ⟨K,hK⟩ := hf.bdd
  have hm : Continuous (f s) := hf.cont.comp (continuous_const.prodMk continuous_id)
  have hif : Integrable (f s) μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable K ?_
    filter_upwards [hn] with y hy
    rw [norm_of_nonneg (hf.nn s hs y hy)]
    exact hK s hs y hy
  have hx : Integrable (fun y => s*q*max y v) μ :=
    (hi.sup (integrable_const v)).const_mul _
  have ht : Integrable (fun y => if y ≤ v then s*miss b p q s - s*q*v - C else 0) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hm' : Integrable (fun y => s * miss b p q s - C - s*q*max y v) μ :=
    (integrable_const _).sub hx
  rw [Trial.totalGain_eq hi,← integral_const_mul,← integral_const_mul,
    ← smul_eq_mul,← integral_const,← integral_sub (integrable_const _) hx,
    ← integral_sub hm' (hif.const_mul s)]
  refine integral_mono_ae (hm'.sub (hif.const_mul s)) ht ?_
  filter_upwards [hn] with y hy
  by_cases h : y ≤ v
  · rw [ite_eq_left h,max_eq_right h]
    linarith only [mul_nonneg hs.1 (hf.nn s hs y hy)]
  · rw [ite_eq_right h,max_eq_left (le_of_not_ge h)]
    unfold miss
    linarith only [hc,mul_le_mul_of_nonneg_left (hl s hs y (hv.trans_lt (lt_of_not_ge h))) hs.1]

end Sharp.Prices.Early
