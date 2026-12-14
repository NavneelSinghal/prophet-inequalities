module

public import ProphetSecretary.Proofs.Prices.MovementSlope
public import ProphetSecretary.Proofs.Games.Rate
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-! No-hit probabilities and the slope of continuation values. For any
subset of ordinary labels the survival probability up to u is at least
q to the power u. We compare finite partial products before passing to
the limit, so this applies to countably many labels and a stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {S : Set ℕ} {u s t : ℝ}

private theorem factor {p : ℝ} (hp : p < 1) (hu : u ∈ Icc 0 1) :
    exp (log (1-p)*u) ≤ 1-u*p := by
  have h := convexOn_exp.2 (mem_univ (log (1-p))) (mem_univ (0:ℝ))
    hu.1 (sub_nonneg.mpr hu.2) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,exp_zero,
    exp_log (sub_pos.mpr hp),mul_comm u (log (1-p))] at h
  exact h.trans_eq (by ring)

private theorem ordinary_prod (h : E.valid) (hS : S ⊆ E.ordinary.active) (u : ℝ) :
    Multipliable (S.mulIndicator (fun i => 1-u*E.pᵢ i)) := by
  have hs := First.p_sum (E := E) (S := S) ⟨h.1.1,h.2.1,h.2.2.1⟩ (fun _ hi => (hS hi).1)
  apply multipliable_subtype_iff_mulIndicator.mp
  simpa only [sub_eq_add_neg,Function.comp_def] using! Real.multipliable_one_add_of_summable (hs.mul_left u).neg

private theorem label_lower (h : E.valid) (hS : S ⊆ E.ordinary.active)
    (hu : u ∈ Icc 0 1) (hp : 0 < ∏' i : E.ordinary.active, (1-E.pᵢ i)) :
    exp (log (∏' i : E.ordinary.active, (1-E.pᵢ i))*u) ≤ ∏' i : S, (1-u*E.pᵢ i) := by
  let f := E.ordinary.active.mulIndicator (fun i => 1-E.pᵢ i)
  let g := S.mulIndicator (fun i => 1-u*E.pᵢ i)
  have hf : Multipliable f := by
    simpa only [f,one_mul] using ordinary_prod h (S := E.ordinary.active) le_rfl 1
  have hg : Multipliable g := ordinary_prod h hS u
  have hl : ∀ i ∈ E.ordinary.active, E.pᵢ i < 1 := h.2.2.2.2.2.2.2.2.2.1
  have hpos (i : ℕ) : 0 < f i := by
    by_cases hi : i ∈ E.ordinary.active
    · simpa [f,hi] using sub_pos.mpr (hl i hi)
    · simp [f,hi]
  rw [tprod_subtype E.ordinary.active (fun i => 1-E.pᵢ i)] at hp ⊢
  rw [tprod_subtype S (fun i => 1-u*E.pᵢ i)]
  refine le_of_tendsto_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp ((hf.hasProd.log hp.ne').mul_const u))
    hg.hasProd (.of_forall fun a => ?_)
  change exp (log (∏ i ∈ a, f i)*u) ≤ ∏ i ∈ a, g i
  rw [Real.log_prod (fun i _ => (hpos i).ne'),Finset.sum_mul,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ?_
  by_cases hi : i ∈ E.ordinary.active
  · have hh := factor (hl i hi) hu
    by_cases hs : i ∈ S
    · simpa only [f,g,mulIndicator_of_mem hi,mulIndicator_of_mem hs] using hh
    · simpa only [f,g,mulIndicator_of_mem hi,mulIndicator_of_notMem hs] using
        hh.trans (sub_le_self 1 (mul_nonneg hu.1 measureReal_nonneg))
  · simp [f,g,hi,mt (@hS i) hi]

theorem reach_lower (h : E.valid) (hS : S ⊆ E.ordinary.active)
    (hs : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    let F := E.G.subset S s
    exp (-E.rate*u) ≤ F.sample.real (First.reach F u) := by
  have hU : E.G.finiteUnit := ⟨h.1.1,h.2.1,h.2.2.1⟩
  have : IsFiniteMeasure E.G.ν := ⟨(First.stream_pos hU).1⟩
  have := First.subset_finite hU S s
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  have he := Normal.q_eq h.2.2.2.1
  rw [he] at hq
  have hp := pos_of_mul_pos_left hq (exp_pos _).le
  have hν : (E.G.subset S s).ν.real (Ioi 0) = s * E.G.ν.real (Ioi 0) := by
    rw [Game.subset,Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1]
    rfl
  dsimp only
  rw [First.reach_law (bounded_subset h.2.2.2.1 S hs) hu,hν,Normal.rate,neg_neg,
    he,log_mul hp.ne' (exp_pos _).ne',log_exp,add_mul,exp_add]
  change _ ≤ (∏' i : ↥(E.G.active ∩ S), (1-u*E.pᵢ i)) * _
  rw [inter_eq_right.mpr (show S ⊆ E.G.active from fun _ hi => (hS hi).1)]
  refine mul_le_mul (label_lower h hS hu hp) (exp_le_exp.mpr ?_) (exp_pos _).le
    ((exp_pos _).le.trans (label_lower h hS hu hp))
  rw [neg_mul,mul_comm _ u,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left measureReal_nonneg hs.2) hu.1

theorem elapsed_lower (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Icc (0:ℝ) 1) :
    let F := E.G.subset S s
    T₀ E.rate ≤ ∫ z, elapsed (F.play firstPositive z) ∂uniform.prod F.sample := by
  let F := E.G.subset S s
  have hF := bounded_subset h.2.2.2.1 S hs
  have hf : F.finiteCount := (E.G.intensity_subset S hs _).trans_lt h.2.2.1
  have := sample_prob hF
  let f (u : ℝ) := F.sample.real (First.reach F u)
  have hm : Antitone f := by
    intro x y hxy
    exact measureReal_mono (fun _ hw e he hp => hxy.trans (hw e he hp))
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1
  rw [sub_self,sub_zero] at he
  refine le_trans ?_ ((First.elapsed_reach hF hf).trans he).symm.le
  exact intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) hm.intervalIntegrable
    (fun _ hu => reach_lower h hS hs hu)

theorem slope (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioc s 1) : T₀ E.rate * (t-s) ≤ E.G.v S t-E.G.v S s := by
  let F := E.G.subset S s
  have hs' := Ioc_subset_Icc_self hs
  have hF := bounded_subset h.2.2.2.1 S hs'
  have hf : F.finiteCount := (E.G.intensity_subset S hs' _).trans_lt h.2.2.1
  rw [le_sub_comm]
  change F.V ≤ _
  refine csSup_le ⟨_,wait,F.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨r',hr',hv,hp⟩ := reject_zero hF h.1.1.2.1 hr
  have he := (elapsed_lower h hS hs').trans (Movement.first_elapsed_le hF hf hr' hp)
  have H := Thin.dilation h.2.2.2.1 S hs ht hr'
  rw [h.2.1,mul_one] at H
  rw [le_sub_iff_add_le,mul_comm (T₀ E.rate)]
  exact (add_le_add hv (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.1.le))).trans H

end Sharp.Prices.Area
