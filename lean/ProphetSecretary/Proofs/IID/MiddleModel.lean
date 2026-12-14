module

public import ProphetSecretary.Proofs.IID.MiddleEval
public import ProphetSecretary.Proofs.IID.MiddleTaylorEnd
public import ProphetSecretary.Proofs.IID.MiddleRegular
public import ProphetSecretary.Proofs.IID.MiddlePicard
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A certificate contains an initial box, an a priori box over the
step and an endpoint box. The order and all three are explicit. -/
@[expose] public section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle
namespace Model

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Box (n : ℕ) := Fin n → Q
abbrev Field (n : ℕ) := Fin n → Expr n

variable {n : ℕ}

noncomputable def lower (X : Box n) : Vec n := fun i => Q.val (X i).lo
noncomputable def upper (X : Box n) : Vec n := fun i => Q.val (X i).hi
def Mem (X : Box n) (x : Vec n) := ∀ i, (X i).Holds (x i)
def Solves (F : Field n) (I : Set ℝ) (x : ℝ → Vec n) :=
  ∀ t ∈ I, HasDerivWithinAt x (fun i => Expr.eval t (x t) (F i)) I t

theorem mem_iff {X : Box n} {x : Vec n} : Mem X x ↔ x ∈ Icc (lower X) (upper X) :=
  ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩

def compute (F : Field n) (T : Q) (X : Box n) : ℕ → Fin n → Series
  | 0 => fun i => Series.const (X i)
  | k+1 =>
    let f := compute F T X k
    fun i j => if j = k+1 then (Expr.jet k T f (F i) k).byNat (k+1) else f i j

@[simp] theorem compute_zero (F : Field n) (T : Q) (X : Box n) (k : ℕ) (i : Fin n) :
    compute F T X k i 0 = X i := by
  induction k with
  | zero => simp [compute,Series.const]
  | succ k ih => simpa [compute] using ih

theorem compute_holds {F : Field n} {T : Q} {X : Box n} {t : ℝ} {x : ℝ → Vec n}
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hti : t ∈ I)
    (ht : T.Holds t) (hx : Mem X (x t)) (hf : ∀ i, ContDiffOn ℝ ∞ (fun y => x y i) I)
    (hd : Solves F I x) (hok : ∀ i, Expr.ok T X (F i) = true)
    (hr : ∀ y ∈ I, ∀ i, Expr.regular y (x y) (F i)) (k : ℕ) (i : Fin n) :
    Series.Holds (compute F T X k i) I t k (fun y => x y i) := by
  induction k generalizing i with
  | zero =>
    intro j hj
    have := Nat.eq_zero_of_le_zero hj
    subst j
    rw [compute_zero,coeff_zero]
    exact hx i
  | succ k ih =>
    intro j hj
    rw [compute]
    dsimp only
    split
    · subst j
      have he := (Expr.jet_sound hI hti ht ih hf (F i)
        (by simpa only [compute_zero] using hok i) (fun y hy => hr y hy i)).2
      have hdi (y) (hy : y ∈ I) : HasDerivWithinAt (fun s => x s i)
          ((fun s => Expr.eval s (x s) (F i)) y) I y :=
        hasDerivWithinAt_pi.mp (hd y hy) i
      rw [coeff_step hI hdi hti]
      exact (he k le_rfl).byNat _ (by omega)
    · exact ih i j (by omega)

structure Point (n : ℕ) where
  t : ℤ
  box : Box n

structure Step (n : ℕ) where
  order : ℕ
  whole : Box n
  next : Point n

namespace Step
variable (s : Step n) (a : Point n)
def T : Q := ⟨a.t,s.next.t⟩
def dt := Q.exact (s.next.t-a.t)
def velocities (F : Field n) : Box n := fun i => Expr.range (s.T a) s.whole (F i)
def finish (F : Field n) : Box n :=
  let center := compute F (Q.exact a.t) a.box s.order
  let whole := compute F (s.T a) s.whole (s.order+1)
  fun i => Series.endpoint s.order (center i) (whole i) (s.dt a)
def test (F : Field n) : Bool :=
  decide (a.t < s.next.t) && (List.finRange n).all fun i =>
    Expr.ok (s.T a) s.whole (F i) && Expr.ok (Q.exact a.t) a.box (F i) &&
    (a.box i).subset (s.whole i) &&
    ((a.box i).add ((s.dt a).mul (s.velocities a F i))).subset (s.whole i) &&
    (s.finish a F i).subset (s.next.box i)
end Step

end Model
end Sharp.IID.Middle
