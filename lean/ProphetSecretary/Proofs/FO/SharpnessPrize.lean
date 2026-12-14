module

public import ProphetSecretary.Proofs.FO.SharpnessGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Extreme
open Quad IID.Finite
variable {g u v : ℝ} {n : ℕ}

/- free-order.tex:1799–1858. The jackpot always exceeds the bounded
draw, so taking the maximum with an independent prize is exactly the
mixture used for the finite IID linear programs. -/
def prize (g : ℝ) (n : ℕ) := (n:ℝ) + (B g 1 + 1)
def chance (g : ℝ) (n : ℕ) := g / (n:ℝ) / prize g n
def exampleLaw (g : ℝ) (n : ℕ) := jackpot (bounded g n) (chance g n) (prize g n)

lemma prize_le (hg : g ∈ Ioo (0:ℝ) 1) (n : ℕ) : B g 1 < prize g n ∧ 1 < prize g n := by
  unfold prize
  constructor <;> linarith [B_pos hg,Nat.cast_nonneg (α:=ℝ) n]

lemma prize_pos (hg : g ∈ Ioo (0:ℝ) 1) (n : ℕ) : 0 < prize g n :=
  zero_lt_one.trans (prize_le hg n).2

lemma prize_tendsto (g : ℝ) : Tendsto (prize g) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma chance_mem (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) :
    chance g n ∈ Icc (0:ℝ) 1 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨div_nonneg (div_nonneg hg.1.le (by positivity)) (prize_pos hg n).le,
    (div_le_one (prize_pos hg n)).mpr
      (((div_le_one (by positivity)).mpr (hg.2.le.trans hn')).trans (prize_le hg n).2.le)⟩

lemma example_offer (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) : Offer (exampleLaw g n) :=
  jackpot_offer (bounded_offer hg n) (chance_mem hg hn) (prize_pos hg n).le

lemma chance_mean (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) :
    (n:ℝ) * chance g n * prize g n = g := by
  have hp := prize_pos hg n
  unfold chance
  field_simp

lemma chance_total (hn : 0 < n) (g : ℝ) : (n:ℝ) * chance g n = g / prize g n := by
  rw [chance, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

lemma no_prize (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    (1-chance g n)^k ∈ Icc (1-g/prize g n) 1 := by
  have hp := chance_mem hg hn
  refine ⟨?_,pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1)⟩
  have h := one_add_mul_le_pow (show -2 ≤ -chance g n by linarith [hp.2]) k
  rw [← chance_total hn, sub_eq_add_neg, sub_eq_add_neg]
  linarith [mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by exact_mod_cast hk) hp.1]

lemma prize_bounds (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) :
    (1-(1-chance g n)^n) * prize g n ∈ Icc ((1-g/prize g n)*g) g := by
  let p := chance g n
  let m := ∑ i ∈ Finset.range n, (1-p)^i
  have he : 1-(1-p)^n = m*p := by
    unfold m
    linarith [geom_sum_mul (1-p) n]
  have hlo : (n:ℝ)*(1-g/prize g n) ≤ m := by
    simpa only [m,p,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using Finset.sum_le_sum (s:=Finset.range n) fun i hi =>
      (no_prize hg hn (Finset.mem_range.mp hi).le).1
  have hhi : m ≤ n := by
    simpa only [m,p,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using Finset.sum_le_sum (s:=Finset.range n) fun i hi =>
      (no_prize hg hn (Finset.mem_range.mp hi).le).2
  have hp : 0 ≤ p * prize g n := mul_nonneg (chance_mem hg hn).1 (prize_pos hg n).le
  have hm : (n:ℝ)*(p * prize g n) = g := (mul_assoc _ _ _).symm.trans (chance_mean hg hn)
  rw [he,mul_assoc]
  constructor
  · have h := mul_le_mul_of_nonneg_right hlo hp
    rwa [mul_comm (n:ℝ),mul_assoc,hm] at h
  · exact (mul_le_mul_of_nonneg_right hhi hp).trans_eq hm

theorem prophet_limit (hg : g ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => P (exampleLaw g n) 0 n) atTop (𝓝 (B g 1/g)) := by
  have hl : Tendsto (fun n => 1-g/prize g n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=g)).div_atTop (prize_tendsto g))
  have hs : Tendsto (fun n => (1-chance g n)^n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn using (no_prize hg hn le_rfl).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (no_prize hg hn le_rfl).2
  have hj : Tendsto (fun n => (1-(1-chance g n)^n)*prize g n) atTop (𝓝 g) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun n => (1-g/prize g n)*g) atTop (𝓝 g) by simpa using hl.mul_const g)
      tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn using (prize_bounds hg hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (prize_bounds hg hn).2
  rw [← prophet_identity hg,add_comm]
  apply (show Tendsto (fun n => (1-chance g n)^n * boundedMaximum g +
      (1-(1-chance g n)^n)*prize g n) atTop (𝓝 (boundedMaximum g+g)) by
        simpa using (hs.mul_const (boundedMaximum g)).add hj).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [exampleLaw,jackpot_prophet (bounded_offer hg n) (chance_mem hg hn) le_rfl
    ((bounded_support hg n).mono fun _ hx => hx.2.trans (prize_le hg n).1.le)
    (prize_pos hg n).le, bounded_prophet hg hn]

def err (g : ℝ) (n : ℕ) := (density g 0)^2/((n:ℝ)+1) + g/prize g n * B g 1

lemma err_limit (g : ℝ) : Tendsto (err g) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=(density g 0)^2)).div_atTop
    (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  unfold err
  simpa using h.add
    (((tendsto_const_nhds (x:=g)).div_atTop (prize_tendsto g)).mul_const (B g 1))

theorem gain_bounds (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hu : u ∈ Icc (0:ℝ) 1) :
    density g u - n*(step (exampleLaw g n) (B g u) - B g u) ∈ Icc 0 (err g n) := by
  have hp := chance_mem hg hn
  have hμ := bounded_offer hg n
  have hB := B_mem hg hu
  have hs : step (bounded g n) (B g u) ≤ B g 1 := by
    let := hμ.1
    have h := integral_mono_ae (step_integrable hμ (B g u)) (integrable_const (B g 1))
      ((bounded_support hg n).mono fun _ hx => max_le hx.2 hB.2)
    simpa [step] using h
  have he : step (exampleLaw g n) (B g u) = (1-chance g n) * step (bounded g n) (B g u)
      + chance g n * prize g n := by
    unfold step exampleLaw jackpot
    rw [integral_add_measure ((step_integrable hμ _).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),ENNReal.toReal_ofReal hp.1,
      smul_eq_mul,smul_eq_mul,max_eq_left (hB.2.trans (prize_le hg n).1.le)]
  rw [he]
  have hb := bounded_gain hg hn hu
  have h0 := mul_nonneg (show 0 ≤ (n:ℝ)*chance g n by exact mul_nonneg (by positivity) hp.1)
    (step_nonneg (bounded g n) hB.1)
  have hc := mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp.1)
  unfold err
  rw [← chance_total hn]
  constructor <;> linarith [chance_mean hg hn,hb.1,hb.2]

end Sharp.FO.Extreme
