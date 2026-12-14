module

public import ProphetSecretary.Proofs.Windows.GridPermit

/-! **win:grid** (win.tex, lines 1020–1075).
Choose score representatives by backward induction, then apply one
common shift to round every selected probability. Only affine functions
of the rounded probabilities need to be integrated. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Grid
open Variation

variable {a : Test} {D : Bool} {ρ Y w z : Fn} {q t x y b c : ℝ} {i j k : ℕ}

def line (a : Test) (D : Bool) (ρ Y : Fn) (s : ℕ → ℝ) (i : ℕ) (t : ℝ) :=
  let x := s i
  let b := ρ x
  rnd a b t * retained a D ρ Y i x -
    (J a x b + a.p.Z (x*(1-b))*(rnd a b t - b)) -
    a.p.L (Y x) * ∑ j ∈ Finset.range i, a.b j * pair a b (ρ (s j)) t

def result (a : Test) (D : Bool) (v : ℕ → ℕ) (i : ℕ) :=
  a.charge D i (v i) - a.debit i (v i) * ∑ j ∈ Finset.range i,
    a.b j * (a.u (v j) - a.u (v i))

namespace Input
variable (h : Input a D ρ Y q) {s : ℕ → ℝ} (hs : ∀ i < a.m, Good a D q ρ i (s i))
include h

lemma charge (hi : i < a.m) (hx : Good a D q ρ i x) (ht : t ∈ Ioo (0:ℝ) 1) :
    rnd a (ρ x) t * retained a D ρ Y i x -
      (J a x (ρ x) + a.p.Z (x*(1-ρ x))*(rnd a (ρ x) t - ρ x)) ≤
        a.charge D i (idx a (ρ x) t) := by
  have hu := h.interior hi hx
  have hp := h.u_unit (h.permit hi hx ht).1
  have hJ := h.J_bound (h.t_unit hi.le) hu hx.1.1.le (h.prob hu) hp
  rw [Test.charge]
  dsimp only [rnd]
  split
  next hz =>
    rw [hz,u_zero] at hJ ⊢
    rw [J,sub_zero,intervalIntegral.integral_same] at hJ
    linarith
  next hn =>
    refine sub_le_sub ?_ hJ
    unfold retained
    split
    · rw [mul_zero]
    · exact mul_le_mul_of_nonneg_left (h.valid_round hi hx ht hn).1 hp.1

lemma debit (hi : i < a.m) (hj : j < i) (hx : Good a D q ρ i x)
    (hy : Good a D q ρ j y) (ht : t ∈ Ioo (0:ℝ) 1) :
    a.debit i (idx a (ρ x) t) * (a.b j * (rnd a (ρ y) t - rnd a (ρ x) t)) ≤
      a.p.L (Y x) * (a.b j * pair a (ρ x) (ρ y) t) := by
  have hj' := hj.trans hi
  have hu := h.interior hi hx
  have hx' := h.prob hu
  have hy' := h.prob (h.interior hj' hy)
  have he : a.debit i (idx a (ρ x) t) ≤ a.p.L (Y x) * rnd a (ρ x) t := by
    rw [Test.debit,rnd]
    split
    next hz => rw [hz,u_zero,mul_zero]
    next hn =>
      exact mul_le_mul_of_nonneg_right (h.valid_round hi hx ht hn).2.2
        (h.u_unit (h.permit hi hx ht).1).1
  have hz : 0 ≤ rnd a (ρ y) t - rnd a (ρ x) t :=
    sub_nonneg.mpr (h.u_mono (idx_mono a t (h.ordered hi hj' hj hx hy)))
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg (h.b_nonneg hj') hz)).trans ?_
  rw [mul_assoc,mul_left_comm (rnd _ _ _) (a.b j)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.pair_le hx' hy' ht) (h.b_nonneg hj')) (h.L (h.ym hu)).le

include hs

lemma line_le (hi : i < a.m) (ht : t ∈ Ioo (0:ℝ) 1) :
    line a D ρ Y s i t ≤ result a D (fun j => idx a (ρ (s j)) t) i := by
  refine sub_le_sub (h.charge hi (hs _ hi) ht) ?_
  dsimp only
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj =>
    h.debit hi (Finset.mem_range.mp hj) (hs _ hi) (hs _ ((Finset.mem_range.mp hj).trans hi)) ht

lemma line_mean (hi : i < a.m) : Mean (line a D ρ Y s i) (row a D ρ Y s i) := by
  have hu := h.prob (h.interior hi (hs _ hi))
  have hr := h.rnd_mean hu
  have hm := Mean.sum (k := i) (f := fun j t => a.b j * pair a (ρ (s i)) (ρ (s j)) t)
    (m := fun j => a.b j * (ρ (s i) * (ρ (s j)-ρ (s i)))) (fun j hj =>
      (h.pair_mean hu (h.prob (h.interior (hj.trans hi) (hs j (hj.trans hi))))).cmul _)
  have H := ((hr.mul (retained a D ρ Y i (s i))).sub
    ((Mean.const (J a (s i) (ρ (s i)))).add
      ((hr.sub (Mean.const (ρ (s i)))).cmul (a.p.Z (s i*(1-ρ (s i))))))).sub
    (hm.cmul (a.p.L (Y (s i))))
  rw [sub_self,mul_zero,add_zero] at H
  have eq : (∑ j ∈ Finset.range i, a.b j * (ρ (s i) * (ρ (s j)-ρ (s i)))) =
      ρ (s i) * ∑ j ∈ Finset.range i, a.b j * (ρ (s j)-ρ (s i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq,← mul_assoc,mul_comm (a.p.L _)] at H
  exact H

omit hs in
theorem bound : ∃ v, a.allowed D v ∧
    residual a.p ρ Y (if D then a.star else 0) ≤ a.total D v := by
  obtain ⟨s,hs,hb⟩ := h.sample
  have hm := Mean.sum (f := line a D ρ Y s) (m := row a D ρ Y s)
    (k := a.m) (fun _ hi => h.line_mean hs hi)
  obtain ⟨t,ht,he⟩ := hm.choose
  refine ⟨_,h.allowed hs ht,?_⟩
  rw [Test.total,le_div_iff₀ h.hm,mul_comm]
  exact (hb.trans he).trans (Finset.sum_le_sum fun _ hi => h.line_le hs (Finset.mem_range.mp hi) ht)

end Input
end Sharp.Windows.Grid
