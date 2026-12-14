module

public import ProphetSecretary.Proofs.Windows.GridSample

/-! Common-shift rounding. We replace the covariance calculation by
an affine upper bound on the pair debit, exact in expectation at the
unrounded arguments. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Grid
open Variation

variable {a : Test} {D : Bool} {ρ Y w z : Fn} {q t x y b c : ℝ} {i j k : ℕ}

structure Mean (w : Fn) (x : ℝ) : Prop where
  int : IntervalIntegrable w volume 0 1
  eq : (∫ t in (0:ℝ)..1, w t) = x

namespace Mean

lemma const (x : ℝ) : Mean (fun _ => x) x := ⟨intervalIntegrable_const,by simp⟩

lemma add (h : Mean w x) (k : Mean z y) : Mean (fun t => w t + z t) (x+y) :=
  ⟨h.int.add k.int, by rw [intervalIntegral.integral_add h.int k.int,h.eq,k.eq]⟩

lemma sub (h : Mean w x) (k : Mean z y) : Mean (fun t => w t - z t) (x-y) :=
  ⟨h.int.sub k.int, by rw [intervalIntegral.integral_sub h.int k.int,h.eq,k.eq]⟩

lemma mul (h : Mean w x) (c : ℝ) : Mean (fun t => w t * c) (x*c) :=
  ⟨h.int.mul_const c,by rw [intervalIntegral.integral_mul_const,h.eq]⟩

lemma cmul (h : Mean w x) (c : ℝ) : Mean (fun t => c*w t) (c*x) :=
  ⟨h.int.const_mul c,by rw [intervalIntegral.integral_const_mul,h.eq]⟩

lemma sum {f : ℕ → Fn} {m : ℕ → ℝ} (h : ∀ i < k, Mean (f i) (m i)) :
    Mean (fun t => ∑ i ∈ Finset.range k, f i t) (∑ i ∈ Finset.range k, m i) := by
  have H (i) (hi : i ∈ Finset.range k) := (h i (Finset.mem_range.mp hi)).int
  refine ⟨?_,?_⟩
  · simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum _ H)
  · rw [intervalIntegral.integral_finsetSum H]
    exact Finset.sum_congr rfl fun _ hi => (h _ (Finset.mem_range.mp hi)).eq

lemma choose (h : Mean w x) : ∃ t ∈ Ioo (0:ℝ) 1, x ≤ w t := by
  obtain ⟨t,ht,he⟩ := pick zero_lt_one h.int (Single.in_open 1)
  exact ⟨t,ht,by simpa only [h.eq,sub_zero,one_mul] using he⟩

end Mean

def idx (a : Test) (x t : ℝ) := ⌊(a.n:ℝ)*x+t⌋₊
def rnd (a : Test) (x t : ℝ) := a.u (idx a x t)
def base (a : Test) (x : ℝ) := a.u ⌊(a.n:ℝ)*x⌋₊

def pair (a : Test) (x y t : ℝ) :=
  x*(rnd a y t - rnd a x t) + (rnd a x t - x)*(base a y - base a x)

lemma idx_mono (a : Test) (t : ℝ) (h : x ≤ y) : idx a x t ≤ idx a y t :=
  Nat.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _)

lemma idx_one (a : Test) (ht : t ∈ Ioo (0:ℝ) 1) : idx a 1 t = a.n := by
  rw [idx,mul_one,Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) ht.1.le)]
  exact ⟨le_add_of_nonneg_right ht.1.le, add_lt_add_right ht.2 _⟩

lemma idx_ceiling (a : Test) (hx : x ∈ unit) (hxy : x ≤ y) (ht : t ∈ Ioo (0:ℝ) 1) :
    idx a x t ≤ ⌈a.n*y⌉₊ := by
  apply Nat.le_of_lt_succ
  rw [idx,Nat.floor_lt (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hx.1) ht.1.le),Nat.cast_succ]
  exact add_lt_add_of_le_of_lt ((mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)).trans
    (Nat.le_ceil _)) ht.2

namespace Valid
variable (v : Valid a)
include v

lemma u_mono : Monotone a.u := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) v.hn.le

lemma idx_lower (hx : x ∈ unit) (ht : t ∈ Ioo (0:ℝ) 1) :
    a.u (idx a x t - 1) ≤ x := by
  have h := Nat.floor_le (add_nonneg (mul_nonneg v.hn.le hx.1) ht.1.le)
  rw [Test.u,div_le_iff₀ v.hn,mul_comm]
  rcases Nat.eq_zero_or_pos (idx a x t) with hz|hz
  · rw [hz]; simp [mul_nonneg v.hn.le hx.1]
  · rw [Nat.cast_sub hz,Nat.cast_one,idx]
    linarith [ht.2]

lemma floor_range (hx : x ∈ unit) (ht : t ∈ Ioo (0:ℝ) 1) :
    (rnd a x t = base a x ∧ base a x ≤ x) ∨
    (rnd a x t = base a x + 1/a.n ∧ x ≤ base a x + 1/a.n) := by
  have hz := mul_nonneg v.hn.le hx.1
  have hlow : ⌊a.n*x⌋₊ ≤ idx a x t :=
    Nat.floor_mono (le_add_of_nonneg_right ht.1.le)
  have hu : idx a x t ≤ ⌊a.n*x⌋₊ + 1 := by
    apply Nat.le_of_lt_succ
    rw [idx,Nat.floor_lt (add_nonneg hz ht.1.le),Nat.cast_succ,Nat.cast_succ]
    exact add_lt_add (Nat.lt_floor_add_one _) ht.2
  rcases hlow.eq_or_lt with he|hl
  · left
    rw [rnd,← he,base,Test.u]
    exact ⟨rfl,(div_le_iff₀ v.hn).mpr (by rw [mul_comm x]; exact Nat.floor_le hz)⟩
  · right
    rw [rnd,le_antisymm hu hl,base,Test.u,Test.u,Nat.cast_succ,← add_div]
    exact ⟨rfl,(le_div_iff₀ v.hn).mpr (by rw [mul_comm x]; exact (Nat.lt_floor_add_one _).le)⟩

lemma pair_le (hx : x ∈ unit) (hy : y ∈ unit) (ht : t ∈ Ioo (0:ℝ) 1) :
    rnd a x t * (rnd a y t - rnd a x t) ≤ pair a x y t := by
  have aux : (rnd a x t - x) * ((rnd a y t - base a y) - (rnd a x t - base a x)) ≤ 0 := by
    have H := one_div_pos.mpr v.hn
    rcases v.floor_range hx ht with ⟨he,h⟩|⟨he,h⟩
    · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he.le.trans h))
      rcases v.floor_range hy ht with ⟨h',_⟩|⟨h',_⟩ <;> linarith
    · apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.trans_eq he.symm))
      rcases v.floor_range hy ht with ⟨h',_⟩|⟨h',_⟩ <;> linarith
  unfold pair
  linarith

lemma rnd_mean (hx : x ∈ unit) : Mean (rnd a x) x := by
  have hn := v.hn
  have h : Monotone (rnd a x) := fun _ _ h => v.u_mono (Nat.floor_mono (add_le_add_right h _))
  refine ⟨h.intervalIntegrable,?_⟩
  let m := ⌊a.n*x⌋₊
  let c := (m:ℝ)+1-a.n*x
  have h₀ : 0 ≤ c := sub_nonneg.mpr (Nat.lt_floor_add_one _).le
  have h₁ : c ≤ 1 := by
    have h : (m:ℝ) ≤ a.n*x := Nat.floor_le (mul_nonneg hn.le hx.1)
    unfold c; linarith
  have split (b d : ℝ) (hbd : b ≤ d) (r : ℕ) (he : ∀ t ∈ Ioo b d, idx a x t = r) :
      (∫ t in b..d, rnd a x t) = (d-b)*a.u r := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hbd,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact congrArg a.u (he _ ht)
  have e₁ (t) (ht : t ∈ Ioo 0 c) : idx a x t = m := by
    rw [idx,Nat.floor_eq_iff (add_nonneg (mul_nonneg hn.le hx.1) ht.1.le)]
    exact ⟨(Nat.floor_le (mul_nonneg hn.le hx.1)).trans
      (le_add_of_nonneg_right ht.1.le), by unfold c at ht; linarith [ht.2]⟩
  have e₂ (t) (ht : t ∈ Ioo c 1) : idx a x t = m+1 := by
    rw [idx,Nat.floor_eq_iff (add_nonneg (mul_nonneg hn.le hx.1) (h₀.trans ht.1.le)),Nat.cast_succ]
    have H : a.n*x < (m:ℝ)+1 := Nat.lt_floor_add_one _
    unfold c at ht
    constructor <;> linarith [ht.1,ht.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) h.intervalIntegrable
    h.intervalIntegrable,split 0 c h₀ m e₁,split c 1 h₁ (m+1) e₂]
  unfold c Test.u
  rw [Nat.cast_succ]
  field_simp
  ring

lemma pair_mean (hx : x ∈ unit) (hy : y ∈ unit) :
    Mean (pair a x y) (x*(y-x)) := by
  have H := (((v.rnd_mean hy).sub (v.rnd_mean hx)).cmul x).add
    (((v.rnd_mean hx).sub (Mean.const x)).mul (base a y - base a x))
  rw [sub_self,zero_mul,add_zero] at H
  exact H

end Valid
end Sharp.Windows.Grid
