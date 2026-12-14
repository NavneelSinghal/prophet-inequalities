module

public import ProphetSecretary.Proofs.Windows.StripMomentSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate the finite geometric estimates with the two sets of
unnormalized moment bounds used by the strip checker. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.StripDP.Kernel
open Single

namespace Anchor

variable {a : Test} {n : ℕ} {Y b : ℝ} {D H : ℝ → ℝ}

private theorem integral_series (n : ℕ) (b : ℝ) (w : ℕ → ℝ) (hy : 0 ≤ Y)
    (hd : ContinuousOn D (Icc 0 Y)) (hh : ContinuousOn H (Icc 0 Y)) :
    IntervalIntegrable (fun z => H z * series n w (b*D z)) volume 0 Y ∧
    (∫ z in (0:ℝ)..Y, H z * series n w (b*D z)) =
      ∑ i ∈ Finset.range (n+1), w i * (∫ z in (0:ℝ)..Y, H z * D z^i) * b^i := by
  let f (i : ℕ) (z : ℝ) := H z * (w i * (b*D z)^i)
  have hc (i : ℕ) : ContinuousOn (f i) (Icc 0 Y) :=
    hh.mul (continuousOn_const.mul ((continuousOn_const.mul hd).pow i))
  have he (z : ℝ) : H z * series n w (b*D z) =
      ∑ i ∈ Finset.range (n+1), f i z := Finset.mul_sum ..
  simp_rw [he]
  refine ⟨(continuousOn_finsetSum _ (fun i _ => hc i)).intervalIntegrable_of_Icc hy,?_⟩
  rw [intervalIntegral.integral_finsetSum (f := f)
    (fun i _ => (hc i).intervalIntegrable_of_Icc hy)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : f i = fun z => w i * (H z * D z^i) * b^i := by
    funext z
    unfold f
    rw [mul_pow]
    ring
  rw [hi,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]

private theorem lower {T w : ℕ → ℝ} {F : ℝ → ℝ} (hy : 0 ≤ Y) (hb : 0 ≤ b)
    (hd : ContinuousOn D (Icc 0 Y)) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i ≤ n, T i ≤ ∫ z in (0:ℝ)..Y, D z^i)
    (hf : IntervalIntegrable F volume 0 Y)
    (he : ∀ z ∈ Icc 0 Y, series n w (b*D z) ≤ F z) :
    (∑ i ∈ Finset.range (n+1), w i * T i * b^i) ≤ ∫ z in (0:ℝ)..Y, F z := by
  obtain ⟨hi,hj⟩ := integral_series n b w hy hd (continuousOn_const (c := (1:ℝ)))
  simp only [one_mul] at hi hj
  apply le_trans _ (intervalIntegral.integral_mono_on hy hi hf he)
  rw [hj]
  exact Finset.sum_le_sum fun i hx => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht i (Nat.le_of_lt_succ (Finset.mem_range.mp hx))) (hw i))
    (pow_nonneg hb i)

theorem ratio (ha : Setup a) (hy : Y ∈ unit) (hb : 0 ≤ b)
    (hm : b * (∫ u in (0:ℝ)..Y, a.p.L u) ≤ 4/5) (z : ℝ) (hz : z ∈ Icc 0 Y) :
    b * (∫ u in z..Y, a.p.L u) ∈ Icc (0:ℝ) (4/5) := by
  have hc := ha.hp.1.1
  have hn := fun x hx => (ha.hl x hx).le
  have he := zeta_mono hc hn hb hy (left_mem_Icc.mpr hy.1) hz hz.1
  refine ⟨mul_nonneg hb (intervalIntegral.integral_nonneg hz.2
    (fun _ hx => hn _ ⟨hz.1.trans hx.1,hx.2.trans hy.2⟩)),?_⟩
  unfold ζ at he
  linarith only [he,hm]

end Anchor

open Anchor in
theorem anchor_bounds {a : Test} {b Y : ℝ} {n : ℕ} {T Q : ℕ → ℝ}
    (ha : Setup a) (hy : Y ∈ unit) (hb : 0 ≤ b)
    (hm : b * (∫ u in (0:ℝ)..Y, a.p.L u) ≤ 4/5) (hn : 19 ≤ n)
    (hT : ∀ i ≤ n, T i ≤ ∫ z in (0:ℝ)..Y, (∫ u in z..Y, a.p.L u)^i)
    (hQ : ∀ i ≤ n, (∫ z in (0:ℝ)..Y, a.p.H z * (∫ u in z..Y, a.p.L u)^i) ≤ Q i) :
    Positive a.p.L b Y ∧ polyT n T b ≤ theta a b Y ∧
    polyA n T b ≤ mass a.p.L b Y ∧ moment a.p a.p.L b Y ≤ polyC n Q b := by
  let D (z : ℝ) := ∫ u in z..Y, a.p.L u
  have hc : ContinuousOn D (Icc 0 Y) := by
    have hh := intervalIntegral.continuousOn_primitive_interval_left
      (a := 0) (b := Y) (μ := volume) (f := a.p.L) (by
        rw [uIcc_of_le hy.1]
        exact (ha.hp.1.1.mono (Icc_subset_Icc le_rfl hy.2)).integrableOn_Icc)
    rwa [uIcc_of_le hy.1] at hh
  have he := ratio ha hy hb hm
  have hp : Positive a.p.L b Y := by
    refine ⟨ha.hp.1.1,hb,hy,ha.hl,fun z hz => ?_⟩
    exact sub_pos.mpr ((he z hz).2.trans_lt (by norm_num))
  refine ⟨hp,?_,?_,?_⟩
  · have hi : IntervalIntegrable (fun z => 1/ζ a.p.L b Y z) volume 0 Y :=
      (continuousOn_const.div hp.zcont
        (fun z hz => (hp.zpos z hz).ne')).intervalIntegrable_of_Icc hy.1
    simpa only [one_mul,polyT,theta] using Anchor.lower (w := fun _ => 1) hy.1 hb hc
      (fun _ => zero_le_one) hT hi (fun z hz => theta_le n (he z hz))
  · exact Anchor.lower (w := fun i => (i:ℝ)+1) hy.1 hb hc (fun i => by positivity) hT
      (hp.dens_cont.intervalIntegrable_of_Icc hy.1) (fun z hz => mass_le n (he z hz))
  have hh := (H_cont ha.hp).mono hp.sub
  have hi : IntervalIntegrable (fun z => a.p.H z / ζ a.p.L b Y z ^ 2) volume 0 Y :=
    (hh.div (hp.zcont.pow 2) (fun z hz => (pow_pos (hp.zpos z hz) 2).ne')).intervalIntegrable_of_Icc hy.1
  obtain ⟨hj,hk⟩ := integral_series n b (Anchor.weight n) hy.1 hc hh
  unfold moment
  refine le_trans (intervalIntegral.integral_mono_on hy.1 hi hj ?_) ?_
  · intro z hz
    have hnn : 0 ≤ a.p.H z := by
      have hh := H_mono ha.hp (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩) (hp.sub hz) hz.1
      simpa only [Weights.H,intervalIntegral.integral_same] using hh
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (moment_ge hn (he z hz)) hnn
  · rw [hk]
    exact Finset.sum_le_sum fun i hx => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hQ i (Nat.le_of_lt_succ (Finset.mem_range.mp hx)))
        (weight_nn n i)) (pow_nonneg hb i)

end Sharp.Windows.StripDP.Kernel
