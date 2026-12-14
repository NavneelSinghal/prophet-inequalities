module

public import ProphetSecretary.Proofs.Fixed.DirectRateWeight
public import ProphetSecretary.Proofs.Fixed.DirectCutoffSpent
public import ProphetSecretary.Proofs.Fixed.DirectSmoothRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
namespace Parameter
variable {l L a m z x : ℝ} {S : Set ℝ} {W : ℝ → ℝ → ℝ} {k : ℝ → ℝ}

def weight (k : ℝ → ℝ) (z t s : ℝ) := exp (-(t*z)*(1-s))*k s

theorem weighted_area (hc : Convex ℝ S) (hs : ∀ t ∈ S, 0 ≤ t) (hm : 0 < m)
    (hz : z ∈ unit) (hx : x ∈ unit)
    (hk : Continuous k) (hku : ∀ s ∈ unit, k s ∈ unit) (hki : (∫ s in (0:ℝ)..1, k s) = 1/2)
    (hf : ∀ t ∈ S, ContinuousOn (W t) unit)
    (hb : ∀ t ∈ S, ∀ s ∈ unit, W t s ≤ 1)
    (hw : ∀ t ∈ S, Mark.Cross m (W t))
    (hd : ∀ s ∈ unit, Smooth S (fun t => W t s)) :
    Upper (7/6+1/4/m) S (fun t => Mark.area (weight k z t) (W t) x) ∧
    AntitoneOn (fun t => Mark.area (weight k z t) (W t) x) S := by
  have hi (t : ℝ) : ContinuousOn (weight k z t) unit := by unfold weight; fun_prop
  have hn (t s : ℝ) (h : s ∈ unit) : 0 ≤ weight k z t s :=
    mul_nonneg (exp_pos _).le (hku s h).1
  constructor
  · have hh := moving (S:=S) (W:=W) (b:=weight k z) (M:=fun s => 7/3*k s) x hc hm
      (show (0:ℝ) ≤ 1/2 by norm_num) ((hk.intervalIntegrable _ _).const_mul _)
      (fun s h => mul_nonneg (by norm_num) (hku s h).1) hf hw (fun t _ => hi t)
      (fun t ht s h => ⟨hn _ _ h, (mul_le_of_le_one_left (hku s h).1 (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (hs _ ht) hz.1))
          (sub_nonneg.mpr h.2)))).trans (hku s h).2⟩)
      (fun p hp q hq hpq s h => (hd s h).slope p hp q hq hpq) (by
        intro s h
        have h₀ : z*(1-s) ∈ unit := ⟨mul_nonneg hz.1 (sub_nonneg.mpr h.2),
          (mul_le_of_le_one_right hz.1 (sub_le_self _ h.1)).trans hz.2⟩
        simpa only [weight,neg_mul,mul_assoc] using weighted (hd s h) hs h₀ (hku s h) hx.1
          (fun t ht => hb t ht s h))
    rw [intervalIntegral.integral_const_mul,hki,show (7:ℝ)/3*(1/2) = 7/6 by norm_num,
      show ((1:ℝ)/2)^2 = 1/4 by norm_num] at hh
    exact hh
  intro p hp q hq hpq
  refine intervalIntegral.integral_mono_on zero_le_one
    (Mark.part_int (hi q) (hf q hq) x) (Mark.part_int (hi p) (hf p hp) x) ?_
  intro s h
  refine mul_le_mul ?_ (max_le_max (sub_le_sub ((hd s h).slope p hp q hq hpq).1 le_rfl) le_rfl)
    (le_max_right _ _) (hn p s h)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hpq hz.1))
      (sub_nonneg.mpr h.2))) (hku s h).1

theorem correction_eq (hl : 0 < l) (ha : 0 < a) (_hz : z ∈ unit) (hx : x ∈ unit) :
    correction l a (l*z) x =
      Mark.area (weight (fun s => s) z l) (affine l a).U x +
      Mark.area (weight (fun s => 1-s) z l) (spentExt l a) x := by
  have hu := Mark.part_int (w:=weight (fun s => s) z l)
    (by unfold weight; fun_prop) (Linear.U_cont hl ha) x
  have hv := Mark.part_int (w:=weight (fun s => 1-s) z l)
    (by unfold weight; fun_prop) (spentExt_cont hl a) x
  unfold Mark.area
  rw [← intervalIntegral.integral_add hu hv]
  refine intervalIntegral.integral_congr fun s _ => ?_
  unfold Mark.part weight
  rw [spentExt_pos hl a s hx.1]
  ring

theorem rate_correction (hl : 0 < l) (hu : L ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ unit) (hx : x ∈ unit)
    (hU : ∀ s ∈ unit, Smooth (Icc l L) (fun r => (affine r a).U s))
    (hV : ∀ s ∈ unit, Smooth (Icc l L) (fun r => spentExt r a s)) :
    Upper (7/3+7/4) (Icc l L) (fun r => correction r a (r*z) x) ∧
    AntitoneOn (fun r => correction r a (r*z) x) (Icc l L) := by
  have hr (t : ℝ) (ht : t ∈ Icc l L) : 0 < t := hl.trans_le ht.1
  have hh (t : ℝ) (ht : t ∈ Icc l L) : t ≤ 0.65 := ht.2.trans hu
  have hb (t : ℝ) (ht : t ∈ Icc l L) (s : ℝ) (hs : s ∈ unit) :
      (affine t a).U s ≤ 1 := (price_le_time ⟨hr _ ht,hh _ ht⟩ ha hs).trans hs.2
  have h₁ := weighted_area (W:=fun t => (affine t a).U) (k:=fun s => s)
    (convex_Icc l L) (fun t ht => (hr t ht).le) (show (0:ℝ) < 1/4 by norm_num)
    hz hx continuous_id (fun _ hs => hs) (by rw [integral_id]; norm_num)
    (fun t ht => Linear.U_cont (hr t ht) ha.1) hb
    (fun t ht => pending_cross (hr _ ht) (hh _ ht) ha) hU
  have h₂ := weighted_area (W:=fun t => spentExt t a) (k:=fun s => 1-s)
    (convex_Icc l L) (fun t ht => (hr t ht).le) (show (0:ℝ) < 1/3 by norm_num)
    hz hx (by fun_prop) (fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩)
    (by rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
        norm_num)
    (fun t ht => spentExt_cont (hr _ ht) _) (by
      intro t ht s hs
      unfold spentExt
      split
      · exact (sub_le_self _ ha.1.le).trans hs.2
      · exact ((Linear.bellman (hr _ ht) ((hh _ ht).trans_lt (by norm_num)) ha).order s hs).trans
          (hb _ ht _ hs))
    (fun t ht => spentExt_cross (hr _ ht) (hh _ ht) ha.1) hV
  have hc : Convex ℝ (Icc l L) := convex_Icc _ _
  constructor
  · have hs := upper_mono (upper_add h₁.1 h₂.1) (show _ ≤ (7:ℝ)/3+7/4 by norm_num)
    refine (upper_iff hc).mpr ?_
    intro p hp q hq hpq α β hα hβ he
    rw [correction_eq (hr _ hp) ha.1 hz hx,correction_eq (hr _ hq) ha.1 hz hx,
      correction_eq (hr (α*p+β*q) (hc hp hq hα hβ he)) ha.1 hz hx]
    exact (upper_iff hc).mp hs _ hp _ hq hpq _ _ hα hβ he
  intro p hp q hq hpq
  dsimp only
  rw [correction_eq (hr _ hp) ha.1 hz hx,correction_eq (hr _ hq) ha.1 hz hx]
  exact add_le_add (h₁.2 hp hq hpq) (h₂.2 hp hq hpq)

end Parameter
end Sharp.Fixed.DirectCheck
