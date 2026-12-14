module

public import ProphetSecretary.Proofs.IID.MiddleModel

/-! A successful integer step encloses an actual solution of the field
from every point of the starting box. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Model

variable {n : ℕ} {a : Point n} {s : Step n} {F : Field n}

def Segment (F : Field n) (W : Box n) (a b : Point n) : Prop :=
  Q.val a.t ≤ Q.val b.t ∧ ∀ y, Mem a.box y → ∃ x : ℝ → Vec n,
    x (Q.val a.t) = y ∧
    Solves F (Icc (Q.val a.t) (Q.val b.t)) x ∧
    (∀ t ∈ Icc (Q.val a.t) (Q.val b.t), Mem W (x t)) ∧
    Mem b.box (x (Q.val b.t))

theorem Step.sound (ht : s.test a F = true) : Segment F s.whole a s.next := by
  rw [Step.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  have hab := Q.val_lt.mpr ht.1
  let l := Q.val a.t
  let u := Q.val s.next.t
  let V := s.velocities a F
  have hall (i : Fin n) := ht.2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hall
  have ok0 (i : Fin n) := (hall i).1.1.1.2
  have ok1 (i : Fin n) := (hall i).1.1.1.1
  have hd : (s.dt a).Holds (u-l) := by
    simpa [sub_eq_add_neg,l,u,dt] using Q.exact_holds (s.next.t-a.t)
  have he (t) (h : t ∈ Icc l u) (z : Vec n) (hz : z ∈ Icc (lower s.whole) (upper s.whole))
      (i : Fin n) := Expr.range_sound (T := s.T a) (show (s.T a).Holds t from h)
          (mem_iff.mpr hz) (F i) (ok1 i)
  have hr (t) ht (z) hz (i) := (he t ht z hz i).1
  have hv (t) (h : t ∈ Icc l u) (z : Vec n) (hz : z ∈ Icc (lower s.whole) (upper s.whole)) :
      (fun i => Expr.eval t z (F i)) ∈ Icc (lower V) (upper V) :=
    mem_iff.mp fun i => (he t h z hz i).2
  obtain ⟨C,hC⟩ := Expr.uniform_lip hr
  refine ⟨hab.le,?_⟩
  intro y hy
  have hy' : Mem s.whole y := fun i => (hy i).subset (hall i).1.1.2
  have hv₀ := hv l (left_mem_Icc.mpr hab.le) y (mem_iff.mp hy')
  have hab' : lower V ≤ upper V := hv₀.1.trans hv₀.2
  have hs (v : Vec n) (hv : v ∈ Icc (lower V) (upper V)) :
      y + (u-l) • v ∈ Icc (lower s.whole) (upper s.whole) :=
    mem_iff.mp fun i => ((hy i).add (hd.mul (mem_iff.mpr hv i))).subset (hall i).1.2
  obtain ⟨x,hx,h⟩ := picard hab.le (mem_iff.mp hy') (Expr.time_cont hr) hC hv
    (hs _ (left_mem_Icc.mpr hab')).1 (hs _ (right_mem_Icc.mpr hab')).2
  have hd' : Solves F (Icc l u) x := fun t ht => (h t ht).2
  have hw (t) ht := mem_iff.mpr (h t ht).1
  have hf := Expr.solution_smooth hr hab h
  have hi := uniqueDiffOn_Icc hab
  have hx₀ : Mem a.box (x l) := by rw [show x l = y from hx]; exact hy
  have hreg (t) ht := hr t ht _ (h t ht).1
  have hcenter := compute_holds hi (left_mem_Icc.mpr hab.le)
    (Q.exact_holds a.t) hx₀ hf hd' ok0 hreg s.order
  refine ⟨x,hx,hd',hw,fun i => ?_⟩
  have hwide (t) (ht : t ∈ Icc l u) :=
    compute_holds hi ht (show (s.T a).Holds t from ht) (hw t ht) hf hd' ok1 hreg (s.order+1) i
  exact (Series.endpoint_holds hab (hf i) hd (hcenter i) hwide).subset (hall i).2

end Sharp.IID.Middle.Model
