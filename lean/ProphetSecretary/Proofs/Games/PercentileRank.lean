module

public import ProphetSecretary.Proofs.Games.PercentileSum
public import ProphetSecretary.Proofs.Games.PercentileWait
public import ProphetSecretary.Proofs.Games.PercentileCal
public import ProphetSecretary.Proofs.Games.PercentilePositive

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {i j : ℕ} {y : ℝ} {μ : Law}

variable {E : Normal}
open Raise

def rankBound (f : ℝ) := f * max 0.150 (0.277/(1+1.085*f))

theorem scalar {f r : ℝ} (hf : f ∈ Ioc (0:ℝ) 1) (hr : 0 ≤ r)
    (hw : 0.277 * (1/2+(1-r)/19.332) ≤ r / f)
    (ht : 0.277-1.085*r ≤ r/f) : rankBound f ≤ r := by
  rw [le_div_iff₀ hf.1] at hw ht
  rw [rankBound,mul_max_of_nonneg _ _ hf.1.le, max_le_iff]
  constructor
  · have hh := mul_le_mul_of_nonneg_left hf.2 hr
    norm_num at hw ⊢
    linarith only [hw,hh,hr,hf.1]
  · have hp := hf.1
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [ht]

theorem rank_of_raise (h : E.valid) (hi : i ∈ E.G.active) (hy : 0 < y)
    (hs : supports (E.G.law i) y) (hne : i = 0 → E.a < y) (hc : 0 < c)
    (hu : c < 0.723) (hr : Setup E.G i y) :
    rankBound (E.G.beat i y) ≤ (E.G.law i).real (Iio y) := by
  let G := E.G
  let f := G.beat i y
  let r := (G.law i).real (Iio y)
  have := sample_prob hr.bound
  have := (hr.bound.2.2.1 i hi).1.1
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr1 : r ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
  have hf1 : f ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
  have hc1 : c < 1 := by linarith
  have hpos := positive h hi hy hs hne hr
  have hest := bounds hr h.1 hc1
  have main (a : ℝ) (ha : ∀ j ∈ G.indices, j ≠ i+1 → ∀ x ∈ Ioo 0 y, supports (G.marks j) x →
      a ≤ (1-c) * (1-G.meanTime i j x)) : a ≤ r/f :=
    (mul_le_mul_iff_left₀ hpos).mp ((total_le hr ha).trans (hest.1.trans hest.2))
  apply scalar ⟨hr.beat,hf1⟩ hr0
  · refine main _ ?_
    intro j hj hji x hx _
    have ht := wait_time h hi hj hji hx hc hu
    change E.G.meanTime i j x ≤ 1/2 - (1-r)/19.332 at ht
    apply mul_le_mul (by linarith) (by linarith only [ht]) (add_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hr1) (by norm_num))) (by linarith)
  · refine main _ ?_
    intro j hj hji x hx hs'
    have ht := calibration_time h hi hj hji hx hs' hc hc1
    change _ ≤ 3*c*r/2 at ht
    change 0.277-1.085*r ≤ (1-c)*(1-E.G.meanTime i j x)
    linarith only [ht,hu,mul_le_mul_of_nonneg_right hu.le hr0,hr0]

end Sharp.PS.Percentile
