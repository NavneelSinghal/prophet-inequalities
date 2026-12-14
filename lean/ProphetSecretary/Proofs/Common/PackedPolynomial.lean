module

public import ProphetSecretary.Proofs.Common.PackedOrder
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A natural polynomial evaluated at the packing base represents all
its coefficients. Its value at one bounds every coefficient. Use that
single bound to exclude carries in products before comparing lanes. -/
@[expose] public section
noncomputable section
namespace Sharp.PackedPolynomial
open Polynomial PackedOrder
open scoped Polynomial

def atUnit (p : ℕ[X]) (d : ℕ) (u : ℝ) : ℝ :=
  if u = 1 then p.coeff d
  else (1-u)^d * p.eval₂ (Nat.castRingHom ℝ) (u/(1-u))

variable {a b : ℕ[X]} {d e n B : ℕ} {u : ℝ}

theorem pack_eval (B : ℕ) (hn : a.natDegree < n) :
    pack B n a.coeff = a.eval B := by
  rw [eval_eq_sum_range' hn]
  suffices ∀ f : ℕ → ℕ, pack B n f = ∑ i ∈ Finset.range n, f i * B^i from this a.coeff
  clear hn
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    intro f
    rw [pack, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero,mul_one,pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem coeff_le_one (ha : a.natDegree ≤ d) (i : ℕ) (hi : i ≤ d) :
    a.coeff i ≤ a.eval 1 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ha)]
  simp only [one_pow,mul_one]
  exact Finset.single_le_sum (f:=a.coeff) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem atUnit_add (a b : ℕ[X]) (d : ℕ) (u : ℝ) :
    atUnit (a+b) d u = atUnit a d u + atUnit b d u := by
  by_cases hu : u = 1 <;> simp [atUnit,hu,eval₂_add,mul_add]

theorem atUnit_mul (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ e) :
    atUnit (a*b) (d+e) u = atUnit a d u * atUnit b e u := by
  by_cases hu : u = 1
  · simp [atUnit,hu,coeff_mul_add_eq_of_natDegree_le ha hb]
  · simp only [atUnit,hu,↓reduceIte,eval₂_mul,pow_add]
    ring

theorem atUnit_mono (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (h : ∀ i ≤ d, a.coeff i ≤ b.coeff i) :
    atUnit a d u ≤ atUnit b d u := by
  by_cases hz : u = 1
  · simpa [atUnit,hz] using h d le_rfl
  have ht := sub_nonneg.mpr hu.2
  simp only [atUnit,hz,↓reduceIte,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le ha),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hb)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    (pow_nonneg (div_nonneg hu.1 ht) _)

theorem atUnit_strict (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (h : ∀ i ≤ d, a.coeff i < b.coeff i) :
    atUnit a d u < atUnit b d u := by
  by_cases hz : u = 1
  · simpa [atUnit,hz] using h d le_rfl
  have ht := sub_pos.mpr (lt_of_le_of_ne hu.2 hz)
  simp only [atUnit,hz,↓reduceIte,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le ha),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hb)]
  apply mul_lt_mul_of_pos_left _ (pow_pos ht _)
  apply Finset.sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).le)
      (pow_nonneg (div_nonneg hu.1 ht.le) _)
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos d), by simpa using h 0 (Nat.zero_le d)⟩

theorem difference (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (h : ∀ i ≤ d, a.coeff i ≤ b.coeff i) : ∃ c : ℕ[X], a+c = b ∧ c.natDegree ≤ d := by
  let c : ℕ[X] := ∑ i ∈ Finset.range (d+1), C (b.coeff i - a.coeff i) * X^i
  have he : a+c = b := by
    refine (congrArg (· + c) (a.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le ha))).trans ?_
    unfold c
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (b.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hb)).symm
    apply Finset.sum_congr rfl
    intro i hi
    rw [← add_mul,← map_add,Nat.add_sub_of_le (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
  refine ⟨c,he,natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro i hi
  have hz := natDegree_le_iff_coeff_eq_zero.mp hb i hi
  rw [← he,coeff_add] at hz
  omega

/-- A word of width w+1 per lane. The bound concerns the sum of all
coefficients. The real interpretation includes both endpoints. -/
def Rep (w d bound word : ℕ) (u value : ℝ) : Prop :=
  ∃ p : ℕ[X], p.natDegree ≤ d ∧ p.eval 1 ≤ bound ∧ p.eval (2^(w+1)) = word ∧
    atUnit p d u = value

def test (w d x y : ℕ) : Bool :=
  cmp x y (Nat.mul (2^w) (ones (w+1) (d+1)))

def strict (w d x y : ℕ) : Bool :=
  test w d (Nat.add x (ones (w+1) (d+1))) y

namespace Rep
variable {w m x y : ℕ} {s t : ℝ}

theorem ofNat (w n : ℕ) (u : ℝ) : Rep w 0 n n u n := by
  refine ⟨C n, by simp, by simp, by simp, ?_⟩
  by_cases hu : u = 1 <;> simp [atUnit,hu]

theorem xVar (w : ℕ) (u : ℝ) : Rep w 1 1 (2^(w+1)) u u := by
  refine ⟨X, by simp, by simp, by simp, ?_⟩
  by_cases hu : u = 1
  · simp [atUnit,hu]
  · simp only [atUnit,hu,↓reduceIte,pow_one,eval₂_X]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hu))

theorem complement (w : ℕ) (u : ℝ) : Rep w 1 1 1 u (1-u) := by
  refine ⟨1,by simp,by simp,by simp,?_⟩
  by_cases hu : u = 1
  · rw [atUnit,ite_eq_left hu,coeff_one]
    simp [hu]
  · simp [atUnit,hu]

theorem add (h : Rep w d n x u s) (k : Rep w d m y u t) :
    Rep w d (n+m) (Nat.add x y) u (s+t) := by
  obtain ⟨p,hp,hn,rfl,rfl⟩ := h
  obtain ⟨q,hq,hm,rfl,rfl⟩ := k
  refine ⟨p+q,natDegree_add_le_of_degree_le hp hq,?_,eval_add,atUnit_add ..⟩
  rw [eval_add]
  exact Nat.add_le_add hn hm

theorem mul (h : Rep w d n x u s) (k : Rep w e m y u t) :
    Rep w (d+e) (n*m) (Nat.mul x y) u (s*t) := by
  obtain ⟨p,hp,hn,rfl,rfl⟩ := h
  obtain ⟨q,hq,hm,rfl,rfl⟩ := k
  refine ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),?_,eval_mul,atUnit_mul hp hq⟩
  rw [eval_mul]
  exact Nat.mul_le_mul hn hm

theorem weaken (h : Rep w d n x u s) (hm : n ≤ m) : Rep w d m x u s := by
  obtain ⟨p,hp,hn,rfl,rfl⟩ := h
  exact ⟨p,hp,hn.trans hm,rfl,rfl⟩

theorem lane {w : ℕ} (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (an : a.eval 1 < 2^w) (bn : b.eval 1 < 2^w)
    (c : test w d (a.eval (2^(w+1))) (b.eval (2^(w+1))) = true) :
    ∀ i ≤ d, a.coeff i ≤ b.coeff i := by
  unfold test at c
  rw [← pack_eval _ (Nat.lt_succ_of_le ha),← pack_eval _ (Nat.lt_succ_of_le hb)] at c
  change cmp _ _ (2^w * ones (w+1) (d+1)) = true at c
  rw [repeat_eq (Nat.succ_pos w)] at c
  have H := cmp_sound (w:=w) (n:=d+1) (a:=a.coeff) (b:=b.coeff)
    (fun i hi => (coeff_le_one ha i (Nat.le_of_lt_succ hi)).trans_lt an)
    (fun i hi => (coeff_le_one hb i (Nat.le_of_lt_succ hi)).trans_lt bn) c
  exact fun i hi => H i (Nat.lt_succ_of_le hi)

theorem sub (h : Rep w d n x u s) (k : Rep w d m y u t)
    (hn : n < 2^w) (hm : m < 2^w) (c : test w d y x = true) :
    Rep w d n (Nat.sub x y) u (s-t) := by
  obtain ⟨p,hp,hpn,rfl,rfl⟩ := h
  obtain ⟨q,hq,hqm,rfl,rfl⟩ := k
  obtain ⟨r,he,hr⟩ := difference hq hp (lane hq hp (hqm.trans_lt hm) (hpn.trans_lt hn) c)
  subst p
  rw [eval_add] at hpn
  refine ⟨r,hr,by omega,?_,?_⟩
  · rw [eval_add]
    exact (Nat.add_sub_cancel_left _ _).symm
  · rw [atUnit_add,add_sub_cancel_left]

theorem le (h : Rep w d n x u s) (k : Rep w d m y u t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hn : n < 2^w) (hm : m < 2^w)
    (c : test w d x y = true) : s ≤ t := by
  obtain ⟨p,hp,hpn,rfl,rfl⟩ := h
  obtain ⟨q,hq,hqm,rfl,rfl⟩ := k
  exact atUnit_mono hp hq hu (lane hp hq (hpn.trans_lt hn) (hqm.trans_lt hm) c)

theorem ltSub (h : Rep w d n x u s) (k : Rep w d m y u t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hn : n+1 < 2^w) (hm : m < 2^w)
    (c : strict w d x y = true) : s < t ∧ Rep w d m (Nat.sub y x) u (t-s) := by
  obtain ⟨p,hp,hpn,rfl,rfl⟩ := h
  obtain ⟨q,hq,hqm,rfl,rfl⟩ := k
  unfold strict test at c
  rw [← pack_eval _ (Nat.lt_succ_of_le hp),← pack_eval _ (Nat.lt_succ_of_le hq)] at c
  change cmp (_ + _) _ (2^w * ones (w+1) (d+1)) = true at c
  rw [repeat_eq (Nat.succ_pos w),ones_eq (Nat.succ_pos w),pack_add] at c
  have H := cmp_sound (w:=w) (n:=d+1) (a:=fun i => p.coeff i + 1) (b:=q.coeff)
    (fun i hi => (Nat.add_le_add_right ((coeff_le_one hp i (Nat.le_of_lt_succ hi)).trans hpn) 1).trans_lt hn)
    (fun i hi => (coeff_le_one hq i (Nat.le_of_lt_succ hi)).trans_lt (hqm.trans_lt hm)) c
  have hi : ∀ i ≤ d, p.coeff i < q.coeff i := fun i h => H i (Nat.lt_succ_of_le h)
  refine ⟨atUnit_strict hp hq hu hi, ?_⟩
  obtain ⟨r,he,hr⟩ := difference hp hq (fun i h => (hi i h).le)
  subst q
  rw [eval_add] at hqm
  refine ⟨r,hr,by omega,?_,?_⟩
  · rw [eval_add]
    exact (Nat.add_sub_cancel_left _ _).symm
  · rw [atUnit_add, add_sub_cancel_left]

theorem pow (h : Rep w d n x u s) (k : ℕ) :
    Rep w (d*k) (n^k) (x^k) u (s^k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, pow_zero]
    simpa using ofNat w 1 u
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ, pow_succ, pow_succ]
    exact ih.mul h

end Rep
end Sharp.PackedPolynomial
