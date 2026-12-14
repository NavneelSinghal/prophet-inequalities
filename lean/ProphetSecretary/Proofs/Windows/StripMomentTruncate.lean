module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Degree-six moment bounds for a probability strip. All coefficients
are natural numbers. Discarding higher powers gives a lower bound, and
moving their full mass to degree six gives an upper bound. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Truncate
open Polynomial Finset

def param (l r : ℕ) : ℕ[X] := C (l-1) + C (r-l)*X
def ordinary (l r : ℕ) (c : ℕ → ℕ) : ℕ[X] :=
  ∑ j ∈ range 25, C (c j)*param l r^j

def value (u : ℝ) : ℕ[X] →+* ℝ := eval₂RingHom (Nat.castRingHom ℝ) u

def cut (f : ℕ[X]) := ∑ i ∈ range 7, C (f.coeff i)*X^i
def tail (f : ℕ[X]) := f.eval 1 - (cut f).eval 1
def upper (f : ℕ[X]) (i : ℕ) := f.coeff i + if i = 6 then tail f else 0
def hom (a : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range 7, C (a i)*X^i*(1+X)^(6-i)

@[simp] theorem value_C (u : ℝ) (n : ℕ) : value u (C n) = n :=
  eval₂_C _ _
@[simp] theorem value_X (u : ℝ) : value u X = u := eval₂_X _ _

theorem value_ordinary (l r : ℕ) (c : ℕ → ℕ) (u : ℝ) :
    value u (ordinary l r c) =
      ∑ j ∈ range 25, (c j:ℝ)*(((l-1:ℕ):ℝ)+((r-l:ℕ):ℝ)*u)^j := by
  simp only [ordinary,param,map_sum,map_pow,map_mul,map_add,value_C,value_X]

theorem coeff_cut (f : ℕ[X]) {i : ℕ} (hi : i ≤ 6) : (cut f).coeff i = f.coeff i := by
  rw [cut,finsetSum_coeff]
  simp [show i < 7 by omega]

theorem eval_cut (f : ℕ[X]) : (cut f).eval 1 = ∑ i ∈ range 7, f.coeff i := by
  simp [cut,eval_finsetSum]

theorem value_cut (f : ℕ[X]) (u : ℝ) :
    value u (cut f) = ∑ i ∈ range 7, (f.coeff i:ℝ)*u^i := by
  simp only [cut,map_sum,map_mul,map_pow,value_C,value_X]

private theorem split_mass (f : ℕ[X]) {n : ℕ} (hn : f.natDegree < n) (h7 : 7 ≤ n) :
    f.eval 1 = (cut f).eval 1 + ∑ i ∈ Ico 7 n, f.coeff i := by
  rw [eval_eq_sum_range' hn,eval_cut,sum_range_add_sum_Ico _ h7]
  simp

theorem mass (f : ℕ[X]) : (cut f).eval 1 + tail f = f.eval 1 := by
  have he := split_mass f (by omega : f.natDegree < f.natDegree+7) (by omega)
  unfold tail
  omega

theorem bounds (f : ℕ[X]) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    value u (cut f) ≤ value u f ∧
    value u f ≤ value u (cut f) + (tail f:ℝ)*u^6 := by
  let n := f.natDegree+7
  have hn : f.natDegree < n := by unfold n; omega
  have h7 : 7 ≤ n := by unfold n; omega
  have he := split_mass f hn h7
  have ht : tail f = ∑ i ∈ Ico 7 n, f.coeff i := by unfold tail; omega
  have hf : value u f = value u (cut f) + ∑ i ∈ Ico 7 n, (f.coeff i:ℝ)*u^i := by
    rw [value_cut,sum_range_add_sum_Ico _ h7]
    exact eval₂_eq_sum_range' (Nat.castRingHom ℝ) hn u
  rw [hf,ht,Nat.cast_sum,Finset.sum_mul]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu i))
  · exact add_le_add_right (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu hv (by have := (mem_Ico.mp hi).1; omega)) (Nat.cast_nonneg _)) _

theorem hom_top (a : ℕ → ℕ) : (hom a).coeff 6 = ∑ i ∈ range 7, a i := by
  rw [hom,finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left h,
    coeff_one_add_X_pow,Nat.choose_self,Nat.cast_one,mul_one]

theorem hom_degree (a : ℕ → ℕ) : (hom a).natDegree ≤ 6 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [hom,finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  have h : i ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (h.trans hn.le),
    coeff_one_add_X_pow,Nat.choose_eq_zero_of_lt (by omega : 6-i < n-i),Nat.cast_zero,mul_zero]

theorem hom_value (a : ℕ → ℕ) {u : ℝ} (hu : u < 1) :
    (1-u)^6 * value (u/(1-u)) (hom a) = ∑ i ∈ range 7, (a i:ℝ)*u^i := by
  have hn := (sub_pos.mpr hu).ne'
  have he : 1 + u/(1-u) = 1/(1-u) := by
    calc
      _ = (1-u)/(1-u) + u/(1-u) := by rw [div_self hn]
      _ = _ := by rw [← add_div,sub_add_cancel]
  rw [hom,map_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [map_mul,map_mul,value_C,map_pow,value_X,map_pow,map_add,map_one,value_X,
    he,div_pow,div_pow,one_pow,← mul_div_assoc (a i:ℝ),div_mul_div_comm,mul_one,
    ← pow_add,Nat.add_sub_of_le h,mul_div_cancel₀ _ (pow_ne_zero _ hn)]

theorem upper_sum (f : ℕ[X]) (u : ℝ) :
    (∑ i ∈ range 7, (upper f i:ℝ)*u^i) = value u (cut f) + (tail f:ℝ)*u^6 := by
  rw [value_cut]
  simp only [upper,Nat.cast_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_eq_single 6]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem hom_bounds (f : ℕ[X]) {u : ℝ} (hu : 0 ≤ u) (hv : u < 1) :
    (1-u)^6 * value (u/(1-u)) (hom f.coeff) ≤ value u f ∧
    value u f ≤ (1-u)^6 * value (u/(1-u)) (hom (upper f)) := by
  rw [hom_value _ hv,hom_value _ hv,upper_sum,← value_cut]
  exact bounds f hu hv.le

theorem endpoint (f : ℕ[X]) :
    (hom f.coeff).coeff 6 ≤ f.eval 1 ∧ (hom (upper f)).coeff 6 = f.eval 1 := by
  rw [hom_top,hom_top,← eval_cut]
  refine ⟨le_of_add_le_left (mass f).le,?_⟩
  rw [← mass f,eval_cut]
  simp [upper,sum_add_distrib]

/-- In the checker the coefficients arrive in descending order. After
each multiply-add the mask retains precisely degrees zero through six. -/
def horner (l r : ℕ) : ℕ → (ℕ → ℕ) → ℕ[X]
  | 0, _ => 0
  | n+1, c => cut (horner l r n (fun j => c (j+1))*param l r + C (c 0))

def scalar (r : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, c => scalar r n (fun j => c (j+1))*(r-1) + c 0

private theorem expand (l r n : ℕ) (c : ℕ → ℕ) :
    (∑ j ∈ range (n+1), C (c j)*param l r^j) =
      (∑ j ∈ range n, C (c (j+1))*param l r^j)*param l r + C (c 0) := by
  rw [sum_range_succ',pow_zero,mul_one,Finset.sum_mul]
  simp only [pow_succ,mul_assoc]

theorem horner_coeff (l r n : ℕ) (c : ℕ → ℕ) {i : ℕ} (hi : i ≤ 6) :
    (horner l r n c).coeff i =
      (∑ j ∈ range n, C (c j)*param l r^j).coeff i := by
  induction n generalizing c i with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,coeff_cut _ hi,expand,coeff_add,coeff_add,coeff_mul,coeff_mul]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have h := Finset.mem_antidiagonal.mp hk
    rw [ih _ (show k.1 ≤ 6 by omega)]

theorem horner_eq (l r : ℕ) (c : ℕ → ℕ) :
    horner l r 25 c = cut (ordinary l r c) := by
  ext i
  by_cases hi : i ≤ 6
  · rw [coeff_cut _ hi]
    exact horner_coeff _ _ _ _ hi
  have zero (g : ℕ[X]) : (cut g).coeff i = 0 := by
    rw [cut,finsetSum_coeff]
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega : i ≠ j)]
  rw [zero,horner,zero]

theorem scalar_eq {l r : ℕ} (hl : 1 ≤ l) (hr : l ≤ r) (n : ℕ) (c : ℕ → ℕ) :
    scalar r n c = (∑ j ∈ range n, C (c j)*param l r^j).eval 1 := by
  have hp : (param l r).eval 1 = r-1 := by
    rw [param,eval_add,eval_mul,eval_C,eval_C,eval_X,mul_one]
    omega
  induction n generalizing c with
  | zero => simp [scalar]
  | succ n ih => rw [scalar,expand,eval_add,eval_mul,eval_C,hp,ih]

theorem tail_eq {l r : ℕ} (hl : 1 ≤ l) (hr : l ≤ r) (c : ℕ → ℕ) :
    scalar r 25 c - (∑ i ∈ range 7, (horner l r 25 c).coeff i) =
      tail (ordinary l r c) := by
  have he (f : ℕ[X]) : (∑ i ∈ range 7, (cut f).coeff i) = (cut f).eval 1 := by
    rw [eval_cut]
    exact sum_congr rfl fun i hi => coeff_cut f (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [horner_eq,he,scalar_eq hl hr]
  rfl

end Sharp.Windows.StripDP.PackedMoment.Truncate
