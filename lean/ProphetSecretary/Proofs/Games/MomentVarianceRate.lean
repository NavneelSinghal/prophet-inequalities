module

import all ProphetSecretary.Proofs.Games.NormalUnitsFinite

public import ProphetSecretary.Proofs.Games.MomentVarianceMark
public import ProphetSecretary.Proofs.Games.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Flow
open scoped Classical
variable {S : State} {s : ℝ}
variable {G : Game} {E : Normal} {B h u v : ℝ} {μ : Law}

/-! Differentiate the squared shortfall between observations by the
finite-game continuation equation. The constant term from differentiating
the running reward gives twice the current shortfall. For each arrival,
mark_rate bounds the remaining terms by the rejection contribution
minus the squared jump and the saved amount upon selection. -/

theorem potential_deriv (h v : ℝ) :
    HasDerivAt (potential h) (-2*pos (h-v)) v := by
  have hd : HasDerivAt (fun x => (h-x)^2-h^2) (-2*(h-v)) v := by
    refine ((((hasDerivAt_id' v).const_sub h).fun_pow 2).sub_const _).congr_deriv ?_
    norm_num
  have hleft (x : ℝ) (hx : x ≤ h) : potential h x = (h-x)^2-h^2 := by
    rw [potential,pos,max_eq_left (sub_nonneg.mpr hx)]
  have hright (x : ℝ) (hx : h ≤ x) : potential h x = 0-h^2 := by
    rw [potential,pos,max_eq_right (sub_nonpos.mpr hx),sq,zero_mul]
  rcases lt_trichotomy v h with hl | rfl | hr
  · rw [pos,max_eq_left (sub_nonneg.mpr hl.le)]
    exact hd.congr_of_eventuallyEq ((gt_mem_nhds hl).mono fun x hx => hleft x (le_of_lt hx))
  · simp only [sub_self,mul_zero] at hd
    have hl : HasDerivWithinAt (potential v) 0 (Iic v) v :=
      hd.hasDerivWithinAt.congr (fun x hx => hleft x hx) (hleft v le_rfl)
    have hr : HasDerivWithinAt (potential v) 0 (Ici v) v :=
      (hasDerivAt_const _ _).hasDerivWithinAt.congr (fun x hx => hright x hx) (hright v le_rfl)
    simp only [pos,sub_self,max_self,mul_zero]
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [pos,max_eq_right (sub_nonpos.mpr hr.le),mul_zero]
    exact (hasDerivAt_const v (0-h^2)).congr_of_eventuallyEq
      ((lt_mem_nhds hr).mono fun x hx => hright x (le_of_lt hx))

def potentialV (G : Game) (h : ℝ) : Trial.Field :=
  fun S s => potential h (continuation G S s)

def streamFee (G : Game) (h : ℝ) (n : ℕ) (v : ℝ) :=
  2*pos (h-v) + charge G h n 0 v

theorem potentialV_zero (hg : regular G B) (hh : 0 ≤ h) : potentialV G h ∅ 0 = 0 := by
  simp [potentialV,potential,Normalize.at_zero hg.2.1,pos,max_eq_left hh]

theorem potentialV_cont (hg : regular G B) (h : ℝ) (S : State) :
    ContinuousOn (potentialV G h S) (Icc 0 1) :=
  (show Continuous (potential h) by unfold potential pos;fun_prop).comp_continuousOn
    (Cut.continuous_v hg.1 hg.2.1 S)

theorem flow_deriv (hg : regular G B) (hS : ↑S ⊆ G.active) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (potentialV G h S)
      (-2*pos (h-continuation G S s)*income G S s) s :=
  (potential_deriv h _).comp s (hasDerivAt_income hg hS (first_equation _ _ hg S hS) hs)

theorem stream_rate (hg : regular G B) (hh : 0 ≤ h) (hv : 0 ≤ v) (n : ℕ) :
    -2*pos (h-v)*gain G.ν v + G.ν.real univ * potential h v + charge G h n 0 v ≤
      ∫ x, if x ≤ v then potential h v else 0 ∂G.ν := by
  have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
  have he : streamJump G.ν h v = ∫ x, changeB h v v x ^ 2 ∂G.ν := by
    simp only [streamJump,drop_eq]
  have hw := mark_rate (stream_integrable hg) (hg.2.2.2.2.mono fun _ hx => hx.1.le)
    hh hv hv he.le n
  simp only [sub_self,mul_zero,add_zero] at hw
  exact hw

theorem label_rate (hg : regular G B) {i : ℕ} (hi : i ∈ G.active)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    -2*pos (h-u)*(gain (G.law i) v + v - u) + potential h u + charge G h n (i+1) v ≤
      ∫ x, if x ≤ v then potential h v else 0 ∂G.law i := by
  have ho := (hg.1.2.2.1 i hi).1
  have := ho.1
  have hw := mark_rate ho.2.2 ho.2.1 hh hu hv (jump_le hh hu hv) n
  rw [probReal_univ,one_mul,one_mul,← add_sub_assoc] at hw
  exact hw

theorem rate (hg : regular G B) (hJ : G.J = 1) (hh : 0 ≤ h) (n : ℕ)
    (hS : ↑S ⊆ G.active) (hs : s ∈ Ioo 0 1) :
    let d := potentialV G h
    let p := Trial.price G 0
    (-2)*pos (h-continuation G S s)*income G S s +
      (G.ν.real univ + S.card/s)*d S s ≤
      Restore.rateFees (-(Trial.fee G (streamFee G h n)))
        (fun i => Trial.fee G (charge G h n (i+1))) S s +
        (∫ x, if x ≤ p S s then d S s else 0 ∂G.ν) +
      ∑ i ∈ S, (∫ x, if x ≤ p (S.erase i) s then d (S.erase i) s else 0 ∂G.law i)/s := by
  intro d p
  have hu := Trial.vpos hg S (Ioo_subset_Ioc_self hs)
  have ht := stream_rate hg hh hu n
  have hl (i : ℕ) (hi : i ∈ S) :=
    div_le_div_of_nonneg_right (label_rate hg (hS hi) hh hu
      (Trial.vpos hg (S.erase i) (Ioo_subset_Ioc_self hs)) n) hs.1.le
  have hsum := Finset.sum_le_sum hl
  simp only [add_div,mul_div_assoc,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  simp only [d,p,potentialV,Restore.rateFees,Pi.neg_apply,Trial.fee_at _ _ _ (Ioo_subset_Icc_self hs),
    Trial.price_at _ _ _ (Ioo_subset_Icc_self hs),Trial.plus,streamFee,income,hJ]
  linarith only [hsum,ht,show (S.card:ℝ) / s * potential h (continuation G S s) =
    S.card * (potential h (continuation G S s) / s) by ring]

end Sharp.PS.Moment
