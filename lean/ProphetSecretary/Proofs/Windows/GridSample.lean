module

public import ProphetSecretary.Proofs.Windows.GridIntegrable

/-! Selection of the score samples, one per cell. Instead of introducing
an independent product space, choose the last point first. Its charge to
all earlier cells is affine in the accumulated weighted tail, so induction
retains the lower bound given by the independent-sampling expectation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Grid
open Variation

variable {a : Test} {D : Bool} {ρ Y w z : Fn} {q t x y b c : ℝ} {i j k : ℕ}

def preMass (a : Test) (ρ : Fn) (k : ℕ) :=
  prim (fun x => a.p.ω x * ρ x) (a.t k)

def actual (a : Test) (ρ : Fn) (s : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, a.b j * ρ (s j)

def row (a : Test) (D : Bool) (ρ Y : Fn) (s : ℕ → ℝ) (i : ℕ) :=
  ρ (s i) * retained a D ρ Y i (s i) - J a (s i) (ρ (s i)) -
    ρ (s i)*a.p.L (Y (s i)) * ∑ j ∈ Finset.range i, a.b j * (ρ (s j)-ρ (s i))

lemma actual_succ (s : ℕ → ℝ) (x : ℝ) :
    actual a ρ (Function.update s i x) (i+1) = actual a ρ s i + a.b i * ρ x := by
  rw [actual,Finset.sum_range_succ,Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_range.mp hj).ne]

lemma row_eq (s : ℕ → ℝ) (x : ℝ) :
    row a D ρ Y (Function.update s i x) i =
      ρ x * retained a D ρ Y i x - J a x (ρ x) -
      ρ x * a.p.L (Y x) * (actual a ρ s i - a.earlier i * ρ x) := by
  rw [row,Function.update_self,actual,Test.earlier,Finset.sum_mul,← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_range.mp hj).ne,mul_sub]

lemma row_same (s : ℕ → ℝ) (x : ℝ) (hi : j < i) :
    row a D ρ Y (Function.update s i x) j = row a D ρ Y s j := by
  rw [row,row,Function.update_of_ne hi.ne]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [Function.update_of_ne ((Finset.mem_range.mp hk).trans hi).ne]

namespace Input
variable (h : Input a D ρ Y q)
include h

lemma pre_cost (hi : i < a.m) (hx : Good a D q ρ i x) :
    cost a D ρ Y x ≤ ρ x * retained a D ρ Y i x - J a x (ρ x) -
      ρ x * a.p.L (Y x) * (preMass a ρ i - a.earlier i * ρ x) := by
  have ht := h.t_unit hi.le
  have hu := h.interior hi hx
  have hs : a.earlier i = prim a.p.ω (a.t i) := by
    have H := intervalIntegral.sum_integral_adjacent_intervals
      (a := a.t) (n := i) (fun k hk =>
        subint h.omega_int (h.t_unit (hk.trans hi).le).1
          (h.t_mono.monotone (Nat.le_succ k)) (h.t_unit (hk.trans hi)).2)
    rw [t_zero] at H
    exact H
  rw [h.cost_eq hi hx,hs,preMass,← h.prefix_eq ht]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h.prob hu).1 (h.L (h.ym hu)).le)
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 hx.1.1.le ?_
    (subint (h.weighted_int _) le_rfl hu.1 hu.2)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy' : y ∈ unit := ⟨hy.1.le,hy.2.trans hu.2⟩
  exact mul_nonneg (h.omega_nonneg hy') (sub_nonneg.mpr (h.anti hy' hu hy.2))

lemma choose_last (hi : i < a.m) (r : ℝ) :
    ∃ x, Good a D q ρ i x ∧
      (a.m:ℝ) * prim (cost a D ρ Y) (a.t (i+1)) - r * preMass a ρ (i+1) ≤
        (a.m:ℝ) * prim (cost a D ρ Y) (a.t i) - r * preMass a ρ i +
          cost a D ρ Y x - r * a.b i * ρ x := by
  have hc := h.cost_int.const_mul (a.m:ℝ)
  have he := h.wr_int.const_mul r
  have hi' := h.t_mono (Nat.lt_succ_self i)
  have hu := h.t_unit hi.le
  have hv := h.t_unit hi
  have H := subint (hc.sub he) hu.1 hi'.le hv.2
  have hg := (h.good_ae hi).and (h.b_eq hi)
  obtain ⟨x,⟨hx,hb⟩,hp⟩ := pick hi' H hg
  refine ⟨x,hx,?_⟩
  change a.p.ω x = a.b i * a.m at hb
  rw [intervalIntegral.integral_sub (subint hc hu.1 hi'.le hv.2)
      (subint he hu.1 hi'.le hv.2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_interval_sub_left
      (subint h.cost_int le_rfl hv.1 hv.2) (subint h.cost_int le_rfl hu.1 hu.2),
    ← intervalIntegral.integral_interval_sub_left
      (subint h.wr_int le_rfl hv.1 hv.2) (subint h.wr_int le_rfl hu.1 hu.2),
    h.width,hb] at hp
  rw [show (1/(a.m:ℝ)) * (a.m * cost a D ρ Y x - r * (a.b i*a.m * ρ x)) =
    cost a D ρ Y x - r*a.b i*ρ x by have hm := h.hm; field_simp] at hp
  unfold preMass prim
  linarith

lemma sample_aux (hk : k ≤ a.m) (r : ℝ) :
    ∃ s : ℕ → ℝ, (∀ i < k, Good a D q ρ i (s i)) ∧
      (a.m:ℝ)*prim (cost a D ρ Y) (a.t k) - r*preMass a ρ k ≤
      (∑ i ∈ Finset.range k, row a D ρ Y s i) - r*actual a ρ s k := by
  induction k generalizing r with
  | zero =>
    exact ⟨fun _ => 0, by simp, by simp [t_zero,prim,preMass,actual]⟩
  | succ k ih =>
    obtain ⟨x,hx,hx'⟩ := h.choose_last hk r
    obtain ⟨s,hs,hs'⟩ := ih (Nat.le_of_succ_le hk) (r + ρ x*a.p.L (Y x))
    refine ⟨Function.update s k x,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
      · rw [Function.update_of_ne h'.ne]; exact hs i h'
      · rw [Function.update_self]; exact hx
    · have eq : (∑ i ∈ Finset.range k, row a D ρ Y (Function.update s k x) i) =
          ∑ i ∈ Finset.range k, row a D ρ Y s i :=
        Finset.sum_congr rfl fun _ hi => row_same s x (Finset.mem_range.mp hi)
      rw [Finset.sum_range_succ,eq,row_eq,actual_succ]
      linarith [h.pre_cost hk hx]

lemma sample : ∃ s : ℕ → ℝ, (∀ i < a.m, Good a D q ρ i (s i)) ∧
    (a.m:ℝ)*residual a.p ρ Y (if D then a.star else 0) ≤
      ∑ i ∈ Finset.range a.m, row a D ρ Y s i := by
  obtain ⟨s,hs,hb⟩ := h.sample_aux (le_refl a.m) 0
  rw [zero_mul,zero_mul,sub_zero,sub_zero,h.t_end] at hb
  exact ⟨s,hs,hb⟩

end Input
end Sharp.Windows.Grid
