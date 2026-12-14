module

public import ProphetSecretary.Proofs.FO.SmallCorrection
import ProphetSecretary.Proofs.FO.Quadrature

/-! Convexity of B₀ and reduction to its two endpoint values, free-order.tex:762–778. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small
open Arrival
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n} {g y : ℝ}

lemma scaled (hg : g ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 0.1) :
    g*1.45*y ∈ Ico (0:ℝ) 1 :=
  ⟨mul_nonneg (mul_nonneg hg.1.le (by norm_num)) hy.1,
    by linarith [mul_le_mul_of_nonneg_left hy.2 hg.1.le,hg.2]⟩

lemma chord (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 0.1) :
    B X a (g*1.45*y) ≤ (1-10*y)*B X a 0 + (10*y)*B X a (g*1.45*0.1) := by
  have hc := scaled hg (show (0.1:ℝ) ∈ Icc 0 0.1 from ⟨by norm_num,le_rfl⟩)
  have hi := cap_int hX ha (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  have hj := cap_int hX ha hc
  unfold B
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one (cap_int hX ha (scaled hg hy))
    ((hi.const_mul _).add (hj.const_mul _)) ?_
  intro u hu
  rw [cap_at hu, cap_at hu,cap_at hu]
  have hp := sub_pos.mpr ((mul_le_of_le_one_right hc.1 hu.2).trans_lt hc.2)
  have hh := Quad.reciprocal_convex (g := 1) (a := 1-10*y) (b := 10*y)
    zero_lt_one zero_lt_one hp (by linarith [hy.2]) (by linarith [hy.1]) (by ring)
  rw [show (1-10*y)*1 + 10*y*(1-g*1.45*0.1*u) = 1-g*1.45*y*u by ring] at hh
  convert mul_le_mul_of_nonneg_left hh (W_mem hX ha hu).1 using 1 <;> ring

def correction (X : Family n) (g : ℝ) (a : Fin n → ℝ) (y : ℝ) :=
  (g^2*1.45^2*B X a (g*1.45*y) - 1.45*(1-g))/(1-1.45*y)

lemma endpoints (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 0.1) :
    correction X g a y ≤ max (correction X g a 0) (correction X g a 0.1) := by
  let M := max (correction X g a 0) (correction X g a 0.1)
  have h₀ : correction X g a 0 ≤ M := le_max_left _ _
  have h₁ : correction X g a 0.1 ≤ M := le_max_right _ _
  rw [correction, mul_zero, div_le_iff₀ (by norm_num)] at h₀
  rw [correction, div_le_iff₀ (by norm_num)] at h₁
  change _ ≤ M
  rw [correction, div_le_iff₀ (by linarith [hy.2])]
  linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1-10*y by linarith [hy.2]),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 10*y by linarith [hy.1]),
    mul_le_mul_of_nonneg_left (chord hX ha hg hy) (show 0 ≤ g^2*1.45^2 by positivity)]

lemma label (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (hq : q a ≤ 0.01) (i : Fin n) :
    a i*(load X g a i - 1)/(1-1.45*a i) ≤ Ui X g a i - a i +
      (a i)^2*max (correction X g a 0) (correction X g a 0.1) := by
  have hy : a i ∈ Icc (0:ℝ) 0.1 := ⟨(ha.1 i).le, Loss.speed_bound hq i⟩
  have hp : 0 < 1-1.45*a i := by linarith [hy.2]
  have hc : g*1.45*a i ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos (mul_pos hg.1 (by norm_num)) (ha.1 i), (scaled hg hy).2⟩
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (endpoints hX ha hg hy) (sq_nonneg _)))
  rw [correction]
  rw [div_le_iff₀ hp,add_mul,mul_assoc _ (_/_),div_mul_cancel₀ _ hp.ne']
  linarith only [tilt hX ha hg i hc (b := 1.45*a i) (by ring)]

/-- Equation (smallgoal). -/
theorem smallgoal (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (hq : q a ≤ 0.01) :
    (∑ i, a i*(load X g a i - 1)/(1-1.45*a i))/q a ≤ (U X g a - 1)/q a +
      max (correction X g a 0) (correction X g a 0.1) := by
  have hp := Loss.q_pos hX ha
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => label hX ha hg hq i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ha.2, ← Finset.sum_mul] at hh
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm _ (q a)]
  exact hh

end Sharp.FO.Small
