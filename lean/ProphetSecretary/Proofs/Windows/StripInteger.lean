module

public import ProphetSecretary.Proofs.Windows.StripRecurrence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer units of tools/window_strip_dp.cpp. Probability knots are
on the half grid. A factor stored by the verifier is paired with an
unscaled prefix sum of the step weights. -/

@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Integer

def price (v : ℤ) := (v:ℝ)/(2000*2^43*10^9)
def factor (v : ℤ) := (v:ℝ)*4000/2^43
def weight (v : ℤ) := (v:ℝ)/(4000*10^9)
def prob (x : ℤ) := (x:ℝ)/2000

structure Col where
  top : ℤ
  f : ℤ
  tail : ℤ
  g : ℤ
  curv : ℤ

structure Bill where
  first : ℤ
  last : ℤ
  cost : ℤ
  debit : ℤ

def Col.read (p : Col) : Column :=
  ⟨price p.top,factor p.f,price p.tail,factor p.g,price p.curv⟩

def Bill.read (c : Bill) (x : ℤ) : Fee :=
  ⟨price c.first,price c.last,price c.cost,(1-prob x)*factor c.debit⟩

def vertical (s B x : ℤ) (p : Col) (c : Bill) := decide (
  (s-1)*p.curv ≤ s*(c.cost-s*c.first) ∧
  -(s-1)*p.curv ≤ s*(c.cost-s*c.last) ∧
  p.tail+c.cost ≤ p.top ∧
  p.tail+c.cost+(2000-x)*B*(p.f-p.g-c.debit) ≤ p.top)

variable {s B x y l h : ℤ} {p q : Col} {c : Bill} {right : Bool}

theorem vertical_sound (hv : vertical s B x p c = true) :
    Check s (weight B) (prob x) p.read (c.read x) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := of_decide_eq_true hv
  have a := (Int.cast_le (R:=ℝ)).mpr h₀
  have b := (Int.cast_le (R:=ℝ)).mpr h₁
  have d := (Int.cast_le (R:=ℝ)).mpr h₂
  have e := (Int.cast_le (R:=ℝ)).mpr h₃
  push_cast at a b d e
  constructor <;> norm_num [weight,prob,Col.read,Bill.read,price,factor] <;> linarith only [a,b,d,e]

structure Pair where
  A : ℤ
  H : ℤ

def Pair.read (a : Pair) : Point := ⟨price a.A,2000*price a.H⟩

def horizontal (right : Bool) (x y : ℤ) (a b : Pair) := decide (
  a.A-(y-x)*a.H ≤ b.A ∧ a.A-(2000-x)*a.H ≤ b.A-(2000-y)*b.H ∧
  (right = true → a.A ≤ b.A+(y-x)*b.H))

theorem horizontal_sound {a b : Pair} (h : horizontal right x y a b = true) :
    Compare right (prob x) (prob y) a.read b.read := by
  obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true h
  have e := (Int.cast_le (R:=ℝ)).mpr h₀
  have d := (Int.cast_le (R:=ℝ)).mpr h₁
  push_cast at e d
  refine ⟨⟨?_,?_⟩,?_⟩
  · norm_num [Pair.read,price,prob]
    linarith only [e]
  · norm_num [Point.D,Pair.read,price,prob]
    linarith only [d]
  · intro hr
    have hu := (Int.cast_le (R:=ℝ)).mpr (h₂ hr)
    push_cast at hu
    norm_num [Pair.read,price,prob]
    linarith only [hu]

def Col.start (p : Col) (l : ℤ) : Pair := ⟨p.top,l*p.f⟩
def Col.finish (p : Col) (h : ℤ) : Pair := ⟨p.tail,h*p.g⟩
def Col.middle (p : Col) (l h : ℤ) : Pair := ⟨p.top+p.tail+p.curv,l*p.g+h*p.f⟩

theorem Col.start_eq (p : Col) (l : ℤ) : (p.start l).read = p.read.start (weight l) := by
  unfold Col.start Pair.read Col.read Column.start
  congr 1
  unfold weight price factor
  push_cast
  ring

theorem Col.finish_eq (p : Col) (h : ℤ) : (p.finish h).read = p.read.finish (weight h) := by
  unfold Col.finish Pair.read Col.read Column.finish
  congr 1
  unfold weight price factor
  push_cast
  ring

theorem Col.middle_eq (p : Col) (l h : ℤ) :
    (p.middle l h).read = p.read.middle (weight l) (weight h) := by
  unfold Col.middle Pair.read Col.read Column.middle
  congr 1 <;> unfold price <;> simp only [weight,factor] <;> push_cast <;> ring

def side (right : Bool) (l h x y : ℤ) (p q : Col) (inner : Bool) :=
  horizontal right x y (p.start l) (q.start l) &&
  horizontal right x y (p.finish h) (q.finish h) &&
  (!inner || horizontal right x y (p.middle l h) (q.middle l h))

theorem side_sound {inner : Bool} {t : ℝ} (hₜ : t ≠ 1 → inner = true)
    (hs : side right l h x y p q inner = true) :
    TimeCheck right (weight l) (weight h) t (prob x) (prob y) p.read q.read := by
  simp only [side,Bool.and_eq_true] at hs
  refine ⟨?_,?_,?_⟩
  · rw [← Col.start_eq,← Col.start_eq]
    exact horizontal_sound hs.1.1
  · rw [← Col.finish_eq,← Col.finish_eq]
    exact horizontal_sound hs.1.2
  · intro ht
    rw [← Col.middle_eq,← Col.middle_eq]
    apply horizontal_sound
    simpa [hₜ ht] using hs.2

end Sharp.Windows.StripDP.Integer
