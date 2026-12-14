module

public import ProphetSecretary.Proofs.Fixed.CentralODE
public import ProphetSecretary.Proofs.Fixed.RaisedRoot
public import ProphetSecretary.Proofs.Fixed.CentralLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bellman equations for the plans in the central check. The normalization
in LogPlan.stream only needs the parameters of the raised stream, since
the original list of labels does not occur in its game. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.RaisedCheck
open Loss
variable {l a z G d B x k s : ℝ} {ν : Law} {p : Schedule} {φ : Fn}

open PS IID.Finite Game.Prize PS.Approximation LogPlan

structure Prices (p : Schedule) (φ : Fn) : Prop where
  cont : ContinuousOn p.U unit
  spent_cont : ContinuousOn p.v unit
  mono : MonotoneOn p.U unit
  spent : MonotoneOn p.v unit
  order : ∀ s ∈ unit, p.v s ≤ p.U s
  pending : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => t * p.U t)
    (s * φ (p.U s) + pos (p.v s)) s
  used : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt p.v (φ (p.v s)) s

private theorem prices (hg : 0 < G) (hd : d ∈ Icc 0 B) (hm : positiveMarks ν B)
    (hp : p.streamPrices d G ν) : Prices p (fun x => (1+LogPlan.payoff ν (d+G*x))/G) := by
  have max_price (x : ℝ) : max d (d+G*x) = d + G * pos x := by
    rw [pos,mul_max_of_nonneg _ _ hg.le,mul_zero,← max_add_add_left,add_zero,max_comm]
  let u := (restricted d ν 1).v {0}
  let v := (restricted d ν 1).v ∅
  have hc : ContinuousOn u (Icc 0 1) := cont hd hm {0}
  have he : ContinuousOn v (Icc 0 1) := cont hd hm ∅
  have ha : Approx d ν u v := approx Copy.estimate hd hm
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hu (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : u s = d + G*p.U s := by
    rcases hs.1.eq_or_lt with h0'|h0'
    · subst s
      rw [hp.1,mul_zero,add_zero]
      exact tendsto_nhds_unique (ha.pending 0 h0)
        (tendsto_const_nhds.congr' (.of_forall fun _ => by simp [pend,index,U]))
    · exact (hp.2.2 s ⟨h0',hs.2⟩).1.symm
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : v s = d + G*p.v s := by
    rcases hs.1.eq_or_lt with h0'|h0'
    · subst s
      rw [hp.2.1,mul_div_cancel₀ _ hg.ne',add_neg_cancel]
      exact tendsto_nhds_unique (ha.spent 0 h0)
        (tendsto_const_nhds.congr' (.of_forall fun _ => by simp [used,index,V]))
    · exact (hp.2.2 s ⟨h0',hs.2⟩).2.1.symm
  have hu' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : p.U s = (u s-d)/G := by
    rw [hu s hs,add_sub_cancel_left,mul_div_cancel_left₀ _ hg.ne']
  have hv' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : p.v s = (v s-d)/G := by
    rw [hv s hs,add_sub_cancel_left,mul_div_cancel_left₀ _ hg.ne']
  constructor
  · exact ((hc.sub continuousOn_const).div_const _).congr fun s hs => hu' s hs
  · exact ((he.sub continuousOn_const).div_const _).congr fun s hs => hv' s hs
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
    have hD' := (hD.sub ((hasDerivAt_id' s).mul_const d)).div_const G
    refine (hD'.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hu s (Ioo_subset_Icc_self hs),hv s (Ioo_subset_Icc_self hs),
        max_price]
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
    refine (((hD.sub_const d).div_const G).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hv s (Ioo_subset_Icc_self hs),one_mul,add_zero]
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
      exact hv' t ht

structure Data (l a z : ℝ) (p : Schedule) (φ : Fn) : Prop extends Prices p φ where
  rate : 0 < l
  small : l < 1
  alpha : a ∈ Ioo (0:ℝ) 1
  cutoff : p.α = a
  zero : p.U 0 = 0
  start : p.v 0 = (affine l a).v 0
  anti : Antitone φ
  lower : ∀ x, 1-l*x ≤ φ x
  exact_drift : ∀ x ≤ z, φ x = 1-l*x

theorem data (hr : centralRange l a) (hz : reference l a z) (hs : scale l a z G)
    (hν : raised l a z G ν p) : ∃ φ, Data l a z p φ := by
  let d := G*u l a
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) hr.1.1
  have ha : a ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hr.2.1,
    lt_of_le_of_lt hr.2.2 (by norm_num)⟩
  have hu : 0 < u l a := div_pos
    (sub_pos.mpr (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (mul_pos hl ha.1)))) hl
  have hd : 0 < d := lt_of_lt_of_le (mul_pos (by norm_num) (exp_pos _))
    ((le_max_left _ _).trans hs.1)
  have hg : 0 < G := pos_of_mul_pos_left hd hu.le
  obtain ⟨hα,hf,hm,hy,⟨A,hA⟩,he,hp⟩ := hν
  have hB : positiveMarks ν (max d A) := by
    refine ⟨hf,?_⟩
    filter_upwards [hA,hy] with y h h'
    exact ⟨(hd.trans (lt_add_of_pos_right d (mul_pos hg hz.1))).trans_le h',
      h.trans (le_max_right _ _)⟩
  have : IsFiniteMeasure ν := ⟨hf⟩
  have hi : Integrable id ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (max d A) ?_
    filter_upwards [hB.2] with y h
    simpa [abs_of_pos h.1] using h.2
  have hj (w : ℝ) : Integrable (fun y => pos (y-w)) ν :=
    (hi.sub (integrable_const w)).sup (integrable_const (0:ℝ))
  have hv (w : ℝ) : (∫ y, y-(d+G*w) ∂ν) = (∫ y, y-d ∂ν) - l*(G*w) := by
    simp only [sub_add_eq_sub_sub]
    rw [integral_sub (show Integrable (fun y => y-d) ν from hi.sub (integrable_const _))
      (integrable_const _),integral_const,smul_eq_mul,hm]
  refine ⟨_,prices hg ⟨hd.le,le_max_left _ _⟩ hB hp,hl,
    hr.1.2.trans_lt (by norm_num),ha,hα,hp.1,?_,?_,?_,?_⟩
  · rw [hp.2.1,neg_div,mul_div_cancel_left₀ _ hg.ne']
    simp [affine,u,I]
    ring
  · intro r s hrs
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (integral_mono (hj _) (hj _)
      (fun _ => max_le_max (sub_le_sub_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hrs hg.le)) _) le_rfl))) hg.le
  · intro w
    have hh := integral_mono (show Integrable (fun y => y-(d+G*w)) ν from
      hi.sub (integrable_const _)) (hj (d+G*w)) (fun _ => le_max_left _ _)
    rw [hv] at hh
    dsimp only [LogPlan.payoff]
    rw [le_div_iff₀ hg]
    change G = 1 + ∫ y, y-d ∂ν at he
    linarith only [hh,he]
  · intro w hw
    have hh : LogPlan.payoff ν (d+G*w) = ∫ y, y-(d+G*w) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hy] with y h
      exact max_eq_left (sub_nonneg.mpr ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hw hg.le)).trans h))
    change (1+LogPlan.payoff ν (d+G*w))/G = _
    rw [hh,hv,div_eq_iff hg.ne']
    change G = 1 + ∫ y, y-d ∂ν at he
    linarith only [he]

end Sharp.Fixed.RaisedCheck
