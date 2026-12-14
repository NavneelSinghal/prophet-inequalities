module

public import ProphetSecretary.Proofs.IID.Recursion
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

/-- A zero, an intermediate prize x of probability a, and a jackpot J of probability p. -/
def prizes (x a J p : ℝ) : Law :=
  ENNReal.ofReal (1-a-p) • Measure.dirac 0 +
  ENNReal.ofReal a • Measure.dirac x +
  ENNReal.ofReal p • Measure.dirac J

structure Admissible (x a J p : ℝ) : Prop where
  hx : 1 ≤ x
  ha : 0 ≤ a
  hJ : x ≤ J
  hp : 0 ≤ p
  hs : a + p ≤ 1

variable {x a J p : ℝ}

theorem atom_int (y r : ℝ) (f : ℝ → ℝ) : Integrable f (ENNReal.ofReal r • Measure.dirac y) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem Admissible.offer (h : Admissible x a J p) : Offer (prizes x a J p) := by
  obtain ⟨hx,ha,hJ,hp,hs⟩ := h
  have hx0 : 0 ≤ x := by linarith
  have hJ0 := hx0.trans hJ
  have hz : 0 ≤ 1-a-p := by linarith
  refine ⟨⟨?_⟩, ?_, ((atom_int _ _ id).add_measure (atom_int _ _ id)).add_measure (atom_int _ _ id)⟩
  · simp [prizes]
    rw [← ENNReal.ofReal_add hz ha, ← ENNReal.ofReal_add (add_nonneg hz ha) hp]
    ring_nf
    simp
  · rw [ae_iff]
    simp [prizes, hx0, hJ0]

theorem Admissible.integral (h : Admissible x a J p) (f : ℝ → ℝ) :
    (∫ y, f y ∂prizes x a J p) = (1-a-p)*f 0 + a*f x + p*f J := by
  unfold prizes
  rw [integral_add_measure ((atom_int _ _ f).add_measure (atom_int _ _ f)) (atom_int _ _ f),
    integral_add_measure (atom_int _ _ f) (atom_int _ _ f)]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (show 0 ≤ 1-a-p by linarith [h.hs]),
    ENNReal.toReal_ofReal h.ha, ENNReal.toReal_ofReal h.hp, smul_eq_mul]

theorem Admissible.step_le (h : Admissible x a J p) {z : ℝ} (hz : 0 ≤ z) :
    step (prizes x a J p) z ≤ (1-a)*z + a*max x z + p*J := by
  rw [step, h.integral, max_eq_right hz]
  rcases le_total z J with h' | h'
  · rw [max_eq_left h']
    nlinarith [h.hp]
  · rw [max_eq_right h']
    nlinarith [h.hp, show 0 ≤ J by linarith [h.hJ,h.hx]]

theorem Admissible.P_eq (h : Admissible x a J p) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ J) :
    P (prizes x a J p) b n = J - (1-p)^n*(J-max x b) - (1-a-p)^n*(max x b-b) := by
  have hx : 0 ≤ x := by linarith [h.hx]
  have hJ := hb.trans hb'
  induction n generalizing b with
  | zero => rw [P_zero _ h.offer]; ring
  | succ k ih =>
    rw [P_succ _ _ h.offer, h.integral, max_eq_right hb, max_eq_left hb',
      ih hb hb', ih (le_max_of_le_left hx) (max_le h.hJ hb'), ih hJ le_rfl,
      max_eq_right h.hJ, max_eq_right (le_max_left x b)]
    ring

theorem Admissible.bound (h : Admissible x a J p) (n : ℕ) :
    cn n * (J - (1-p)^n*(J-x) - (1-a-p)^n*(x-1)) ≤ U (prizes x a J p) 1 n := by
  have h1 : (0:ℝ) ≤ 1 := zero_le_one
  have he := prophet_eq n h1 h.offer
  have hp := lt_of_lt_of_le zero_lt_one (P_ge h.offer 1 n)
  have hc := cn_le n h1 h.offer (he.symm ▸ hp)
  rwa [he, h.P_eq _ h1 (h.hx.trans h.hJ), max_eq_left h.hx] at hc

theorem approx (A B T : ℝ) (ht : 0 < T)
    (h : ∀ p : ℝ, 0 < p → p ≤ T → A ≤ B+p) : A ≤ B := by
  by_contra! hn
  have h' := h (min T ((A-B)/2)) (by positivity) (min_le_left _ _)
  linarith [min_le_right T ((A-B)/2)]


/- In the witnesses from preliminaries.tex:22, finite-poisson-comparison.tex:138
and finite-horizons.tex:153–171 we only need the upper bound on the online
value. The limiting Bellman update dominates every finite-jackpot update
by Admissible.step_le. Thus the paper's limiting recursion gives the desired
upper bound directly, without proving convergence in both directions. -/
def upd (x a b z : ℝ) := (1-a)*z + a*max x z + b

def vLim (x a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => upd x a b (vLim x a b n)

def uLim (x a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (((n:ℝ)+1) * upd x a b (uLim x a b n) +
      max 1 (vLim x a b (n+1))) / ((n:ℝ)+2)

theorem Admissible.le_lim (h : Admissible x a J p) {b : ℝ} (hb : p*J = b) (n : ℕ) :
    V (prizes x a J p) n ≤ vLim x a b n ∧ U (prizes x a J p) 1 n ≤ uLim x a b n := by
  have aux {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
      step (prizes x a J p) y ≤ upd x a b z := by
    refine le_trans (step_mono h.offer hyz) ?_
    rw [upd, ← hb]
    exact h.step_le (hy.trans hyz)
  have hv (k : ℕ) : 0 ≤ V (prizes x a J p) k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact step_nonneg _ ih
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have hv' : V (prizes x a J p) (k+1) ≤ vLim x a b (k+1) := aux (hv k) ih.1
    refine ⟨hv', ?_⟩
    rw [U, uLim]
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (aux (U_nonneg k zero_le_one _) ih.2) (by positivity))
      (max_le_max le_rfl hv')) (by positivity)

theorem upper_one : cn 1 ≤ 3/4 := by
  apply approx _ _ (1/2) (by norm_num)
  intro p hp hp'
  have hj : 1 ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith)
  have h : Admissible 1 0 (1/p) p := ⟨le_rfl, le_rfl, hj, hp.le, by linarith⟩
  have hc := (h.bound 1).trans (h.le_lim (b:=1) (by field_simp) 1).2
  rw [show 1/p - (1-p)^1*(1/p-1) - (1-0-p)^1*(1-1) = 2-p by field_simp; ring] at hc
  norm_num [uLim,vLim,upd] at hc
  apply le_of_mul_le_mul_right _ (show 0 < 2-p by linarith)
  nlinarith


theorem upper_two : cn 2 ≤ 3/4 := by
  let f := fun p : ℝ => cn 2 * (2 - (5/2)*p + p^2)
  have he : ∀ᶠ p in 𝓝[>] (0:ℝ), f p ≤ 3/2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with p hp hp'
    change 0 < p at hp
    change p < 1/2 at hp'
    have hj : 1 ≤ (1/2) / p := (le_div_iff₀ hp).mpr (by linarith)
    have h : Admissible 1 0 ((1/2)/p) p := ⟨le_rfl, le_rfl, hj, hp.le, by linarith⟩
    have hc := (h.bound 2).trans (h.le_lim (b:=1/2) (by field_simp) 2).2
    rw [show (1/2)/p - (1-p)^2*((1/2)/p-1) - (1-0-p)^2*(1-1) = 2 - (5/2)*p + p^2
      by field_simp; ring] at hc
    norm_num [uLim,vLim,upd] at hc
    exact hc
  have hh : Continuous f := by unfold f; fun_prop
  have hs := le_of_tendsto (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto he
  norm_num [f] at hs
  linarith

theorem upper_three : cn 3 ≤ 1714857508/2289148885 := by
  let x : ℝ := 63289/43120
  let a : ℝ := 1/28
  let b : ℝ := 551367/1207360
  let f := fun p : ℝ => cn 3 * ((3-3*p+p^2)*b + (1-p)^3*x - (1-a-p)^3*(x-1))
  have he : ∀ᶠ p in 𝓝[>] (0:ℝ), f p ≤ 8749273/4829440 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with p hp hp'
    change 0 < p at hp
    change p < 1/4 at hp'
    have hj : x ≤ b / p := (le_div_iff₀ hp).mpr (by unfold x b; linarith)
    have h : Admissible x a (b/p) p :=
      ⟨by norm_num [x], by norm_num [a], hj, hp.le, by unfold a; linarith⟩
    have hc := (h.bound 3).trans (h.le_lim (b:=b) (by field_simp) 3).2
    rw [show b/p - (1-p)^3*(b/p-x) - (1-a-p)^3*(x-1) =
        (3-3*p+p^2)*b + (1-p)^3*x - (1-a-p)^3*(x-1) by field_simp; ring] at hc
    exact hc.trans (by norm_num [uLim,vLim,upd,x,a,b])
  have hh : Continuous f := by unfold f; fun_prop
  have hs := le_of_tendsto (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto he
  norm_num [f, x, a, b] at hs
  linarith

end Sharp.IID.Finite

