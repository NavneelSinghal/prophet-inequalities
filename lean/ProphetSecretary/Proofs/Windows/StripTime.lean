module

public import ProphetSecretary.Proofs.Windows.StripHorizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic interpolation in the time direction. The middle control is
stored doubled, as Am and Hm in the integer recurrence. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.StripDP

/-- At a given probability control, A and F at both time endpoints and
the quadratic adjustment used to pay the change of charge within the block. -/
structure Column where
  top : ℝ
  f : ℝ
  tail : ℝ
  g : ℝ
  curv : ℝ

namespace Column

def amount (p : Column) (t : ℝ) := line t p.tail p.top + t*(1-t)*p.curv
def factor (p : Column) (t : ℝ) := line t p.g p.f
def start (p : Column) (a : ℝ) : Point := ⟨p.top,a*p.f⟩
def finish (p : Column) (b : ℝ) : Point := ⟨p.tail,b*p.g⟩
def middle (p : Column) (a b : ℝ) : Point :=
  ⟨p.top+p.tail+p.curv,a*p.g+b*p.f⟩
def eval (p : Column) (B t : ℝ) : Point := ⟨p.amount t,B*p.factor t⟩

end Column

/-- When right is true this includes the extra slope check at the right
control. When false it only compares two consecutive grid probabilities. -/
def Compare (right : Bool) (x y : ℝ) (p q : Point) :=
  Next x y p q ∧ (right = true → p.A ≤ q.A + (y-x)*q.H)

def TimeCheck (right : Bool) (a b t x y : ℝ) (p q : Column) :=
  Compare right x y (p.start a) (q.start a) ∧
  Compare right x y (p.finish b) (q.finish b) ∧
  (t ≠ 1 → Compare right x y (p.middle a b) (q.middle a b))

variable {a b t x y z B : ℝ} {p q r : Column} {right : Bool}

private def combine (t x y z : ℝ) := t^2*x+t*(1-t)*y+(1-t)^2*z

private theorem combine_nonneg (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x)
    (hy : t ≠ 1 → 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ combine t x y z := by
  by_cases h : t = 1
  · simpa [combine,h] using hx
  · exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hx)
      (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (hy h))) (mul_nonneg (sq_nonneg _) hz)

theorem TimeCheck.compare (h : TimeCheck right a b t x y p q)
    (ht : t ∈ Icc (0:ℝ) 1) (hb : B = line t b a) :
    Compare right x y (p.eval B t) (q.eval B t) := by
  obtain ⟨hs,he,hm⟩ := h
  subst B
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hh := combine_nonneg ht (sub_nonneg.mpr hs.1.1)
      (fun h => sub_nonneg.mpr (hm h).1.1) (sub_nonneg.mpr he.1.1)
    simp only [combine,Column.eval,Column.amount,Column.factor,line,Column.start,
      Column.middle,Column.finish] at hh ⊢
    linarith only [hh]
  · have hh := combine_nonneg ht (sub_nonneg.mpr hs.1.2)
      (fun h => sub_nonneg.mpr (hm h).1.2) (sub_nonneg.mpr he.1.2)
    simp only [combine,Point.D,Column.eval,Column.amount,Column.factor,line,Column.start,
      Column.middle,Column.finish] at hh ⊢
    linarith only [hh]
  · intro h
    have hh := combine_nonneg ht (sub_nonneg.mpr (hs.2 h))
      (fun h' => sub_nonneg.mpr ((hm h').2 h)) (sub_nonneg.mpr (he.2 h))
    simp only [combine,Column.eval,Column.amount,Column.factor,line,Column.start,
      Column.middle,Column.finish] at hh ⊢
    linarith only [hh]

theorem TimeCheck.pair (h : TimeCheck true a b t x y p q)
    (ht : t ∈ Icc (0:ℝ) 1) (hb : B = line t b a) :
    Pair x y (p.eval B t) (q.eval B t) := by
  have hh := h.compare ht hb
  exact ⟨hh.1,hh.2 rfl⟩

/-- The probability interpolation is linear on the three data controlling A,
and on the two data controlling (1−x)·F. -/
structure Spatial (x y z u w : ℝ) (p q r s : Column) : Prop where
  pos : w = line u x z
  top : s.top = quad u p.top q.top r.top
  tail : s.tail = quad u p.tail q.tail r.tail
  curv : s.curv = quad u p.curv q.curv r.curv
  f : (1-w)*s.f = quad u ((1-x)*p.f) ((1-y)*q.f) ((1-z)*r.f)
  g : (1-w)*s.g = quad u ((1-x)*p.g) ((1-y)*q.g) ((1-z)*r.g)

theorem Spatial.blend {u w : ℝ} {s : Column} (h : Spatial x y z u w p q r s) (B t : ℝ) :
    Blend x y z u w (p.eval B t) (q.eval B t) (r.eval B t) (s.eval B t) := by
  refine ⟨h.pos,?_,?_⟩
  · simp only [Column.eval,Column.amount,line,h.top,h.tail,h.curv,quad]
    ring
  · have hf := h.f
    have hg := h.g
    unfold quad at hf hg
    simp only [Column.eval,Column.factor,line,quad]
    linarith only [congrArg (fun v => t*B*v) hf,congrArg (fun v => (1-t)*B*v) hg]

end Sharp.Windows.StripDP
