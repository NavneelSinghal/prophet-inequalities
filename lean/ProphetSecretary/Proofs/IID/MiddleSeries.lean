module

public import ProphetSecretary.Proofs.IID.MiddleArithmetic
public import ProphetSecretary.Proofs.IID.MiddleElementary
public import ProphetSecretary.Proofs.IID.MiddleTaylorExp
public import ProphetSecretary.Proofs.IID.MiddleTaylorMul

/-! Interval bounds for normalized time derivatives. The evaluator writes
one new coefficient at each iteration of a quotient or exponential. -/
@[expose] public section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle

abbrev Series := ℕ → Q

namespace Series
def zero : Q := Q.exact 0
def sum (f : ℕ → Q) : ℕ → Q
  | 0 => zero
  | n+1 => (sum f n).add (f n)
def const (a : Q) : Series := fun i => if i = 0 then a else zero
def time (a : Q) : Series := fun i => if i = 0 then a else if i = 1 then Q.nat 1 else zero
def add (a b : Series) : Series := fun i => (a i).add (b i)
def neg (a : Series) : Series := fun i => (a i).neg
def mul (a b : Series) : Series := fun j => sum (fun i => (a i).mul (b (j-i))) (j+1)

def fill (a : Q) (step : ℕ → Series → Q) : ℕ → Series
  | 0 => const a
  | n+1 =>
    let f := fill a step n
    fun i => if i = n+1 then step n f else f i

def div (n : ℕ) (a b : Series) : Series :=
  fill ((a 0).div (b 0)) (fun k f =>
    ((a (k+1)).sub (sum (fun i => (f i).mul (b (k+1-i))) (k+1))).div (b 0)) n

def ex (n : ℕ) (a : Series) : Series :=
  fill (a 0).ex (fun k f =>
    (sum (fun i => ((Q.nat (i+1)).mul (a (i+1))).mul (f (k-i))) (k+1)).byNat (k+1)) n

def Holds (s : Series) (I : Set ℝ) (x : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ i ≤ n, (s i).Holds (coeff I f i x)

theorem zero_holds : zero.Holds 0 := by simpa [zero] using Q.exact_holds 0

theorem sum_holds {n : ℕ} {a : Series} {f : ℕ → ℝ}
    (h : ∀ i < n, (a i).Holds (f i)) :
    (sum a n).Holds (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa [sum] using zero_holds
  | succ n ih =>
    rw [sum,Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem fill_holds {a : Q} {step : ℕ → Series → Q} {f : ℕ → ℝ} {n : ℕ}
    (h : a.Holds (f 0)) (hs : ∀ k < n, ∀ b : Series,
      (∀ i ≤ k, (b i).Holds (f i)) → (step k b).Holds (f (k+1))) :
    ∀ i ≤ n, (fill a step n i).Holds (f i) := by
  induction n with
  | zero =>
    intro i hi
    have := Nat.eq_zero_of_le_zero hi
    subst i
    simpa [fill,const] using h
  | succ k ih =>
    have H := ih (fun j hj => hs j (by omega))
    intro i hi
    rw [fill]
    dsimp only
    split
    · subst i
      exact hs k (by omega) _ H
    · exact H i (by omega)

end Series
end Sharp.IID.Middle
