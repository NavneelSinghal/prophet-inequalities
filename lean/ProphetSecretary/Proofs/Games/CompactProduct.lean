module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Limit of the probabilities of no exceedance. Factoring out the
exponential of the negative total leaves factors (1−u) exp(u) in
[1−u²,1]. Consequently small coordinates have uniformly vanishing effect
on the remaining product, even if some of the first factors vanish. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology

namespace Sharp.PS.Compact

namespace ProductLimit

def factor (u : ℝ) := (1-u)*exp u

def partialProd (f : ℕ → ℝ) (k : ℕ) := ∏ i ∈ Finset.range k, factor (f i)

def whole (f : ℕ → ℝ) := (∏' i, (1-f i))*exp (∑' i, f i)

lemma factor_mem {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : factor u ∈ Icc 0 1 := by
  refine ⟨mul_nonneg (sub_nonneg.mpr hu.2) (exp_pos _).le,?_⟩
  rw [factor, ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
  linarith [add_one_le_exp (-u)]

lemma factor_loss {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 1-factor u ≤ u*u := by
  unfold factor
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp u) (sub_nonneg.mpr hu.2)]

lemma partial_mem {f : ℕ → ℝ} (hb : ∀ i, f i ∈ Icc (0:ℝ) 1) (k : ℕ) :
    partialProd f k ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (factor_mem (hb i)).1),
    Finset.prod_le_one₀ (fun i _ => (factor_mem (hb i)).1) (fun i _ => (factor_mem (hb i)).2)⟩

lemma partial_limit {f : ℕ → ℝ} (hs : Summable f) :
    Tendsto (partialProd f) atTop (𝓝 (whole f)) := by
  have hp : Multipliable (fun i => 1-f i) := by
    simpa only [sub_eq_add_neg, Pi.neg_apply] using Real.multipliable_one_add_of_summable hs.neg
  refine Tendsto.congr ?_ (hp.tendsto_prod_tprod_nat.mul hs.tendsto_sum_tsum_nat.rexp)
  intro k
  simp only [partialProd,factor,Real.exp_sum,Finset.prod_mul_distrib]

lemma partial_error {f : ℕ → ℝ} (hb : ∀ i, f i ∈ Icc (0:ℝ) 1)
    {d : ℝ} (hd : 0 < d) {k : ℕ} (ht : ∀ i ≥ k, f i ≤ d)
    {m : ℕ} (hm : k ≤ m) :
    dist (partialProd f m) (partialProd f k) ≤ d * ∑ i ∈ Finset.range m, f i := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [dist_self]
    exact mul_nonneg hd.le (Finset.sum_nonneg fun i _ => (hb i).1)
  | succ m hm ih =>
    refine (dist_triangle _ (partialProd f m) _).trans ?_
    have he : partialProd f (m+1) = partialProd f m * factor (f m) :=
      Finset.prod_range_succ _ _
    have hu := factor_mem (hb m)
    have hv := partial_mem hb m
    have hh : dist (partialProd f (m+1)) (partialProd f m) ≤ d*f m := by
      rw [he, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right hv.1 hu.2)),
        neg_sub, ← mul_one_sub]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hu.2) hv.2).trans
        ((factor_loss (hb m)).trans (mul_le_mul_of_nonneg_right (ht m hm) (hb m).1))
    rw [Finset.sum_range_succ,mul_add,add_comm]
    exact add_le_add ih hh

lemma error {f : ℕ → ℝ} (hb : ∀ i, f i ∈ Icc (0:ℝ) 1) (hs : Summable f)
    {d : ℝ} (hd : 0 < d) {k : ℕ} (ht : ∀ i ≥ k, f i ≤ d) :
    dist (whole f) (partialProd f k) ≤ d * ∑' i, f i := by
  apply le_of_tendsto ((partial_limit hs).dist (tendsto_const_nhds (x := partialProd f k)))
  filter_upwards [eventually_ge_atTop k] with m hm
  exact (partial_error hb hd ht hm).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun i _ => (hb i).1)) hd.le)

lemma fixed_limit {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hl : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) (k : ℕ) :
    Tendsto (fun n => partialProd (f n) k) atTop (𝓝 (partialProd g k)) := by
  exact tendsto_finsetProd (Finset.range k) (fun i _ =>
    (tendsto_const_nhds.sub (hl i)).mul (hl i).rexp)

end ProductLimit

open ProductLimit

theorem product_limit {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {t : ℝ}
    (hb : ∀ n i, f n i ∈ Icc (0:ℝ) 1) (hs : ∀ n, Summable (f n)) (hg : Summable g)
    (ht : Tendsto (fun n => ∑' i, f n i) atTop (𝓝 t))
    (hl : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (hu : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ n, f n i ≤ ε) :
    Tendsto (fun n => ∏' i, (1 - f n i)) atTop
      (𝓝 ((∏' i, (1 - g i)) * Real.exp (-(t - ∑' i, g i)))) := by
  have hc : Tendsto (fun n => whole (f n)) atTop (𝓝 (whole g)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B := |t|+1
    have hp : 0 < B := by unfold B; positivity
    have hB : t < B := (le_abs_self t).trans_lt (lt_add_one _)
    let d := ε/3/B
    have hd : 0 < d := by unfold d; positivity
    have he : d*B = ε/3 := div_mul_cancel₀ _ hp.ne'
    have hε' : 0 < ε/3 := by positivity
    obtain ⟨k,hk⟩ := eventually_atTop.1 (hu d hd)
    obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop k).and
      (Metric.tendsto_nhds.mp (partial_limit hg) _ hε')).exists
    filter_upwards [ht.eventually (gt_mem_nhds hB),
      Metric.tendsto_nhds.mp (fixed_limit hl m) _ hε'] with n hn hn'
    have ha := (ProductLimit.error (hb n) (hs n) hd
      (k := m) (fun i hi => hk i (hm.trans hi) n)).trans
        (mul_le_mul_of_nonneg_left hn.le hd.le)
    rw [he] at ha
    refine (dist_triangle4 _ (partialProd (f n) m) (partialProd g m) _).trans_lt ?_
    linarith only [ha,hn',hm']
  have hh := hc.mul ht.neg.rexp
  simp only [whole,mul_assoc,← Real.exp_add, add_neg_cancel,Real.exp_zero,mul_one] at hh
  rw [neg_sub,sub_eq_add_neg (∑' i, g i)]
  exact hh

end Sharp.PS.Compact
