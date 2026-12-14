module

public import ProphetSecretary.Proofs.IID.FinitePoissonDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite
open scoped Ranked

/-! Homogeneous Bernstein polynomials. Of the n ordinary labels, each has
mass s of still being unseen and mass z of having been rejected already.
The coefficient of each term is the value with k unseen labels. -/

def B (f : ℕ → ℝ) (s z : ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => z*B f s z n + s*B (fun k => f (k+1)) s z n

variable {s z r : ℝ}

theorem continuous_B (n : ℕ) (f : ℕ → ℝ) :
    Continuous (fun q : ℝ × ℝ => B f q.1 q.2 n) := by
  induction n generalizing f with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [B]
    exact (continuous_snd.mul (ih f)).add (continuous_fst.mul (ih _))

theorem B_zero (n : ℕ) (f : ℕ → ℝ) (z : ℝ) : B f 0 z n = z^n*f 0 := by
  induction n with
  | zero => simp [B]
  | succ k ih => rw [B,ih,pow_succ]; ring

theorem B_one (n : ℕ) (f : ℕ → ℝ) : B f 1 0 n = f n := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => simp [B,ih]

theorem B_const (n : ℕ) (x : ℝ) : B (fun _ => x) s z n = (s+z)^n*x := by
  induction n with
  | zero => simp [B]
  | succ k ih => rw [B,ih,pow_succ]; ring

theorem B_add (n : ℕ) (f g : ℕ → ℝ) :
    B (fun k => f k+g k) s z n = B f s z n + B g s z n := by
  induction n generalizing f g with
  | zero => rfl
  | succ k ih => simp only [B,ih]; ring

theorem B_mono (n : ℕ) (hs : 0 ≤ s) (hz : 0 ≤ z)
    {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) : B f s z n ≤ B g s z n := by
  induction n generalizing f g with
  | zero => exact h _
  | succ k ih =>
    rw [B,B]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) hz)
      (mul_le_mul_of_nonneg_left (ih (fun k => h (k+1))) hs)

/-- Weighting by the number of unseen labels singles out one of them. -/
theorem B_count (n : ℕ) (f : ℕ → ℝ) :
    B (fun k => (k:ℝ)*f k) s z (n+1) =
      ((n:ℝ)+1)*s*B (fun k => f (k+1)) s z n := by
  induction n generalizing f with
  | zero => simp [B]
  | succ k ih =>
    rw [B]
    have he : (fun j : ℕ => ((j+1:ℕ):ℝ)*f (j+1)) =
        (fun j : ℕ => (j:ℝ)*f (j+1)+f (j+1)) := by
      funext j
      rw [Nat.cast_succ]; ring
    rw [he,B_add _ (fun j => (j:ℝ)*f (j+1)) (fun j => f (j+1)),ih,
      ih (fun j => f (j+1)), Nat.cast_succ, B]
    ring

theorem B_diff (n : ℕ) (f g : ℕ → ℝ) :
    B (fun j => f j-r*g j) s z n = B f s z n - r * B g s z n := by
  induction n generalizing f g with
  | zero => rfl
  | succ k ih => simp only [B,ih]; ring

/-- Move a small time interval from the unseen mass to the elapsed mass,
with probability r that the label on this interval is rejected. -/
theorem B_deriv (n : ℕ) (f : ℕ → ℝ) (s z r : ℝ) :
    HasDerivAt (fun t => B f (s-t) (z+t*r) (n+1))
      (-((n:ℝ)+1)*B (fun k => f (k+1)-r*f k) s z n) 0 := by
  have ha := (hasDerivAt_id' (0:ℝ)).const_sub s
  have hb : HasDerivAt (fun t => z+t*r) r (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add z)
  induction n generalizing f with
  | zero =>
    simp only [B,Nat.cast_zero,zero_add]
    convert (hb.mul_const (f 0)).add (ha.mul_const (f 1)) using 1
    ring
  | succ k ih =>
    have h := (hb.mul (ih f)).add (ha.mul (ih (fun j => f (j+1))))
    simp only [sub_zero,zero_mul,add_zero] at h
    convert h using 1
    · funext t
      rw [B]
      rfl
    · simp only [Nat.cast_succ,B,B_diff]
      ring


variable {d : ℝ} {μ : Law}

theorem B_U (n : ℕ) (hd : 0 ≤ d) (μ : Law) (s z : ℝ) :
    B (U μ d) s z (n+1) = B (fun k => max d (V μ k)) s z (n+1) +
      ((n:ℝ)+1)*s*B (fun k => step μ (U μ d k)-U μ d (k+1)) s z n := by
  let f := fun k : ℕ => step μ (U μ d (k-1))-U μ d k
  have he : U μ d = fun k : ℕ => max d (V μ k) + (k:ℝ)*f k := by
    funext k
    cases k with
    | zero => simp [U,V,max_eq_left hd]
    | succ k =>
      simp only [f,Nat.add_sub_cancel,Nat.cast_succ,U]
      field_simp
      ring
  calc
    B (U μ d) s z (n+1) = B (fun k : ℕ => max d (V μ k) + (k:ℝ)*f k) s z (n+1) :=
      congrArg (fun u => B u s z (n+1)) he
    _ = _ := by
      rw [B_add,B_count]
      rfl

theorem pending_deriv (n : ℕ) (hd : 0 ≤ d) (μ : Law) (s z r : ℝ) :
    HasDerivAt (fun t => (s-t)*B (U μ d) (s-t) (z+t*r) (n+1))
      (-s*((n:ℝ)+1)*B (fun k => step μ (U μ d k)-r*U μ d k) s z n -
        B (fun k => max d (V μ k)) s z (n+1)) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_sub s).mul (B_deriv n (U μ d) s z r)
  simp only [sub_zero,zero_mul,add_zero] at h
  convert h using 1
  · rw [B_U n hd μ s z]
    have he := B_add (s := s) (z := z) n
      (fun k => step μ (U μ d k)-U μ d (k+1))
      (fun k => U μ d (k+1)-r*U μ d k)
    simp only [sub_add_sub_cancel] at he
    rw [he]
    ring

end Sharp.IID.FinitePoisson
