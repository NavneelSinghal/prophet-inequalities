module

public import ProphetSecretary.Proofs.Fixed.LogPlanValues
public import ProphetSecretary.Proofs.Fixed.LossStream
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.LogPlan
open PS IID.Finite Game.Prize PS.Approximation


/- The pending and spent prices of fix.tex:178–193. Times zero and one
are included in the comparison by taking limits of the same finite
recursions used on the open interval. -/

variable {F : Reduction} {ν : Law} {B : ℝ}

private theorem normalized (F : Reduction) (ν : Law) (x : ℝ) :
    (1+payoff ν (F.d+F.G*x))/F.G = Loss.drift F ν x := by
  simp only [payoff,Loss.drift,sub_add_eq_sub_sub]

private theorem max_price (h : F.base) (x : ℝ) :
    max F.d (F.d+F.G*x) = F.d + F.G * pos x := by
  rw [pos,mul_max_of_nonneg _ _ (Loss.scale_pos h).le,mul_zero,
    ← max_add_add_left,add_zero,max_comm]

theorem stream (hl : Universal.Estimate) (h : F.base) (hν : F.referenceLaw ν) :
    Loss.StreamInput F ν := by
  obtain ⟨A,hA⟩ := hν.2.2.1
  let B := max F.d A
  have hd : F.d ∈ Icc 0 B := ⟨(Loss.d_pos h).le,le_max_left _ _⟩
  have hm : positiveMarks ν B := ⟨hν.1,hA.mono fun _ hy =>
    ⟨(Loss.d_pos h).trans_le hy.1,hy.2.trans (le_max_right _ _)⟩⟩
  let u := (restricted F.d ν 1).v {0}
  let v := (restricted F.d ν 1).v ∅
  have hc : ContinuousOn u (Icc 0 1) := cont hd hm {0}
  have he : ContinuousOn v (Icc 0 1) := cont hd hm ∅
  have ha : Approx F.d ν u v := approx hl hd hm
  have hg := Loss.scale_pos h
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hp := hν.2.2.2.2
  have hu (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : u s = F.d + F.G*F.plan.U s := by
    rcases hs.1.eq_or_lt with h0'|h0'
    · subst s
      rw [hp.1,mul_zero,add_zero]
      exact tendsto_nhds_unique (ha.pending 0 h0)
        (tendsto_const_nhds.congr' (.of_forall fun _ => by simp [pend,index,U]))
    · exact (hp.2.2 s ⟨h0',hs.2⟩).1.symm
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : v s = F.d + F.G*F.plan.v s := by
    rcases hs.1.eq_or_lt with h0'|h0'
    · subst s
      rw [hp.2.1,mul_div_cancel₀ _ hg.ne',add_neg_cancel]
      exact tendsto_nhds_unique (ha.spent 0 h0)
        (tendsto_const_nhds.congr' (.of_forall fun _ => by simp [used,index,V]))
    · exact (hp.2.2 s ⟨h0',hs.2⟩).2.1.symm
  have hu' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : F.plan.U s = (u s-F.d)/F.G := by
    rw [hu s hs,add_sub_cancel_left,mul_div_cancel_left₀ _ hg.ne']
  have hv' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : F.plan.v s = (v s-F.d)/F.G := by
    rw [hv s hs,add_sub_cancel_left,mul_div_cancel_left₀ _ hg.ne']
  constructor
  · exact ((hc.sub continuousOn_const).div_const _).congr fun s hs => hu' s hs
  · intro s hs t ht hst
    rw [hu' s hs,hu' t ht]
    apply div_le_div_of_nonneg_right _ hg.le
    refine sub_le_sub ?_ le_rfl
    exact le_of_tendsto_of_tendsto (ha.pending s hs) (ha.pending t ht)
      ((draw_offer hm).mono fun m ho => U_mono ho _ (index_mono hst m))
  · intro s hs t ht hst
    rw [hv' s hs,hv' t ht]
    apply div_le_div_of_nonneg_right _ hg.le
    refine sub_le_sub ?_ le_rfl
    exact le_of_tendsto_of_tendsto (ha.spent s hs) (ha.spent t ht)
      ((draw_offer hm).mono fun m ho => mono_V ho (index_mono hst m))
  · intro s hs
    rw [hv' s hs,hu' s hs]
    apply div_le_div_of_nonneg_right _ hg.le
    refine sub_le_sub ?_ le_rfl
    exact le_of_tendsto_of_tendsto (ha.spent s hs) (ha.pending s hs)
      ((draw_offer hm).mono fun m ho => V_le_U ho hd.1 _)
  · intro s hs
    have hu₁ := hc.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hv₁ := he.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hD := (ha.pending_bounds hm hd.1).deriv hs continuousAt_id
      (continuousAt_const.add ((payoff_cont hm).continuousAt.comp hu₁))
      (continuousAt_const.max hv₁)
    have hD' := (hD.sub ((hasDerivAt_id' s).mul_const F.d)).div_const F.G
    refine (hD'.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hu s (Ioo_subset_Icc_self hs),hv s (Ioo_subset_Icc_self hs),
        max_price h,← normalized]
      simp only [id_eq]
      field_simp
      ring
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
      simp only [Pi.sub_apply,hu' t ht]
      ring
  · intro s hs
    have hv₁ := he.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hD := (ha.used_bounds hm).deriv hs continuousAt_const
      (continuousAt_const.add ((payoff_cont hm).continuousAt.comp hv₁)) continuousAt_const
    refine (((hD.sub_const F.d).div_const F.G).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hv s (Ioo_subset_Icc_self hs),one_mul,add_zero,normalized]
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
      exact hv' t ht

end Sharp.Fixed.LogPlan
