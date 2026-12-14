module

public import ProphetSecretary.Proofs.Windows.StripMomentLanes
public import ProphetSecretary.Proofs.Windows.StripMomentInduction
import Mathlib.Tactic.Ring

/-! Simultaneous Horner evaluation for the three moment polynomials.
The numerical bounds here depend only on 40-bit input fields and the
probability grid, independently of the moment receipt. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Lanes
open Polynomial Finset PackedOrder PackedPolynomial Truncate
set_option exponentiation.threshold 8192

def t (m j : ℕ) := read40 m (80*j) * 1000^(24-j)
def a (m j : ℕ) := t m j * (j+1)
def c (m j : ℕ) := read40 m (80*j+40) * 1000^(24-j) * (j+1) * (if j = 24 then 6 else 1)

def Valid (l r : ℕ) := 1 ≤ l ∧ l ≤ r ∧ r ≤ 1000
def Small (n : ℕ) (f : ℕ → ℕ) := ∀ j < n, f j ≤ 2^48*1000^(n-(j+1))

private theorem field_bound (m i : ℕ) : read40 m i < 2^40 := by
  change ((m >>> i) &&& (2^40-1)) < 2^40
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem inputs (m : ℕ) : Small 25 (t m) ∧ Small 25 (a m) ∧ Small 25 (c m) := by
  have he (j : ℕ) (hj : j < 25) (i k : ℕ) (hk : k ≤ 150) :
      read40 m i * 1000^(24-j) * k ≤ 2^48*1000^(25-(j+1)) := by
    rw [mul_right_comm,show 25-(j+1) = 24-j by omega]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (field_bound m i).le hk).trans (by decide))
  refine ⟨fun j hj => ?_,fun j hj => he j hj _ (j+1) (by omega),fun j hj => ?_⟩
  · simpa only [mul_one,t] using he j hj (80*j) 1 (by decide)
  · rw [c,mul_assoc]
    exact he j hj _ _ (by split <;> omega)

def suffix (f : ℕ → ℕ) (i : ℕ) := f (i+1)

theorem Small.next {n : ℕ} {f : ℕ → ℕ} (h : Small (n+1) f) : Small n (suffix f) := by
  intro j hj
  simpa only [suffix,Nat.add_sub_add_right] using h (j+1) (Nat.succ_lt_succ hj)

def cap (n : ℕ) := n*2^48*1000^(n-1)

private theorem cap_step (n : ℕ) :
    cap n * 1000 + 2^48*1000^n = cap (n+1) := by
  cases n with
  | zero => simp [cap]
  | succ n =>
    simp only [cap,Nat.add_sub_cancel,pow_succ]
    ring

private theorem cap_small {n : ℕ} (hn : n ≤ 25) : cap n ≤ 2^294 := by
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right (2^48) hn)
    (Nat.pow_le_pow_right (by decide : 0 < 1000) (by omega : n-1 ≤ 24))).trans (by decide)

variable {l r n : ℕ} {f g h : ℕ → ℕ}

private theorem cap_add (hl : Valid l r) (hf : Small (n+1) f)
    {p : ℕ[X]} (hp : p.eval 1 ≤ cap n) :
    (p*param l r + Polynomial.C (f 0)).eval 1 ≤ cap (n+1) := by
  have hu : (param l r).eval 1 ≤ 1000 := by
    rw [param,eval_add,eval_mul,eval_C,eval_C,eval_X,mul_one]
    unfold Valid at hl
    omega
  rw [eval_add,eval_mul,eval_C,← cap_step]
  exact Nat.add_le_add (Nat.mul_le_mul hp hu) (by simpa using hf 0 (Nat.zero_lt_succ n))

theorem horner_bound (hl : Valid l r) (hf : Small n f) :
    (horner l r n f).eval 1 ≤ cap n := by
  induction n generalizing f with
  | zero => simp [horner,cap]
  | succ n ih =>
    rw [horner]
    exact (le_of_add_le_left (mass _).le).trans (cap_add hl hf (ih hf.next))

theorem ordinary_bound (hl : Valid l r) (hf : Small 25 f) :
    (ordinary l r f).eval 1 ≤ 2^294 := by
  have he (k : ℕ) (b : ℕ → ℕ) (hb : Small k b) :
      (∑ j ∈ range k, Polynomial.C (b j)*param l r^j).eval 1 ≤ cap k := by
    induction k generalizing b with
    | zero => simp [cap]
    | succ k ih =>
      rw [sum_range_succ',pow_zero,mul_one]
      have heq : (∑ j ∈ range k, Polynomial.C (b (j+1))*param l r^(j+1)) =
          (∑ j ∈ range k, Polynomial.C (suffix b j)*param l r^j)*param l r := by
        rw [Finset.sum_mul]
        simp only [suffix,pow_succ,mul_assoc]
      rw [heq]
      exact cap_add hl hb (ih _ hb.next)
  exact (he _ _ hf).trans (cap_small le_rfl)

def stage (l r n : ℕ) (f : ℕ → ℕ) :=
  horner l r n (suffix f) * param l r + Polynomial.C (f 0)

private theorem horner_deg (l r n : ℕ) (f : ℕ → ℕ) : (horner l r n f).natDegree ≤ 6 := by
  cases n with
  | zero => simp [horner]
  | succ n => exact cut_degree _

private theorem stage_ok (hl : Valid l r) (hf : Small (n+1) f) (hn : n+1 ≤ 25) :
    (stage l r n f).eval R < R^8 ∧
    (stage l r n f).eval R % R^7 = (horner l r (n+1) f).eval R := by
  have hd : (stage l r n f).natDegree ≤ 7 := by
    have hu : (param l r).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
    exact natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans (Nat.add_le_add (horner_deg ..) hu)) (by simp)
  have hb : (stage l r n f).eval 1 < R :=
    (cap_add hl hf (horner_bound hl hf.next)).trans_lt
      ((cap_small hn).trans_lt (by decide : 2^294 < R))
  exact ⟨eval_lt hd hb, mod_cut hd hb⟩

def loop (l r : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℕ
  | 0, _, _, _ => 0
  | n+1, f, g, h =>
    let prev := loop l r n (suffix f) (suffix g) (suffix h)
    Nat.land (prev * (l-1+(r-l)*R) + join (f 0) (g 0) (h 0)) mask

theorem loop_eq (hl : Valid l r) (hn : n ≤ 25)
    (hf : Small n f) (hg : Small n g) (hh : Small n h) :
    loop l r n f g h = join ((horner l r n f).eval R)
      ((horner l r n g).eval R) ((horner l r n h).eval R) := by
  induction n generalizing f g h with
  | zero => simp [loop,horner,join]
  | succ n ih =>
    rw [loop,ih (Nat.le_of_succ_le hn) hf.next hg.next hh.next,Nat.land_eq]
    obtain ⟨hx,hx'⟩ := stage_ok hl hf hn
    obtain ⟨hy,hy'⟩ := stage_ok hl hg hn
    have hz' := (stage_ok hl hh hn).2
    rw [← hx',← hy',← hz',← mask_join hx hy]
    congr 1
    simp only [join,stage,param,eval_mul,eval_add,eval_C,eval_X]
    ring

end Sharp.Windows.StripDP.PackedMoment.Lanes
