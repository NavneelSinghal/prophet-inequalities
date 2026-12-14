module

public import ProphetSecretary.Proofs.Windows.StripKernelVerified
public import ProphetSecretary.Proofs.Windows.StripKernelMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Propagating the upper bound through a column of brackets.  The
transition only depends on the preceding three terminal coefficients.
The left anchor can reset to zero at any point. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set Single Kernel PackedMoment
open Sharp.Windows.Strip
set_option maxHeartbeats 600000

variable {p : Input} {row : Row} {s : Receipt} {z y : Poly.Strip} {a : Test} {u : ℝ}

def Strip.bound (z : Poly.Strip) (u : ℝ) :=
  z.off u + z.speed u*(z.finish-z.start)

def Strip.enter (a : Test) (z : Poly.Strip) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, Carry a (z.b u) (z.x u) (a.t z.left) (z.off u)

structure Complete (a : Test) (z : Poly.Strip) : Prop where
  enter : z.enter a
  applies : ∀ u ∈ Icc (0:ℝ) 1, ∃ w, Applies a z u w

def Strip.after (y z : Poly.Strip) :=
  let step := fun (k s v : ℕ) => decide (4000*k+s*(y.e-(y.a+1)) ≤ 4000*v)
  decide (y.l = z.l ∧ y.r = z.r ∧ y.nxt = z.left) &&
  step y.k0 y.s0 z.k0 && step y.k1 y.s1 z.k1 && step y.k2 y.s2 z.k2

theorem Strip.initial (a : Test) (h : z.left = 0) : z.enter a := by
  intro u hu
  rw [h,show a.t 0 = 0 by simp [Test.t]]
  apply Carry.zero
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  unfold off square Q
  positivity

theorem quad_mono (hu : u ∈ Icc (0:ℝ) 1) {a b c d e f : ℝ}
    (h₀ : a ≤ d) (h₁ : b ≤ e) (h₂ : c ≤ f) :
    quad u a b c ≤ quad u d e f := by
  have h := quad_nonneg hu (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  unfold quad at h ⊢
  linarith only [h]

theorem square_eq (u : ℝ) (a b c : ℕ) :
    square u a b c / Strip.Q = quad u (a/Strip.Q) (b/Strip.Q) (c/Strip.Q) := by
  unfold square quad
  ring

theorem quad_affine (u x a b c d e f : ℝ) :
    quad u a b c + quad u d e f * x =
    quad u (a+d*x) (b+e*x) (c+f*x) := by
  unfold quad
  ring

private theorem next_le {k s v : ℕ} (ht : y.a < y.e)
    (h : 4000*k+s*(y.e-(y.a+1)) ≤ 4000*v) :
    k/Strip.Q + s/Strip.Q*(y.finish-y.start) ≤ v/Strip.Q := by
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_succ] at h'
  norm_num [Strip.start,Strip.finish,Strip.Q] at h' ⊢
  linarith only [h']

theorem Complete.next (h : Complete a y) (hc : y.after z = true) : z.enter a := by
  simp only [Strip.after,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hl,hr,hn⟩,h₀⟩,h₁⟩,h₂⟩ := hc
  intro u hu
  obtain ⟨w,hw⟩ := h.applies u hu
  rw [← hn,show z.x u = y.x u by rw [Strip.x,Strip.x,hl,hr],
    show z.b u = y.b u by rw [Strip.b,Strip.b,hl,hr]]
  refine hw.advance hu (h.enter u hu) ?_
  unfold Strip.off Strip.speed
  rw [square_eq,square_eq,square_eq,quad_affine]
  exact quad_mono hu (next_le hw.time h₀) (next_le hw.time h₁) (next_le hw.time h₂)

def Strip.ok (z : Poly.Strip) (p : Input) (s : Receipt) (m : MeshWords) :=
  z.checkAll p s && m.check z

theorem Ready.complete {m : MeshWords} (h : Ready p row s) (hm : m.Valid (p.full row))
    (hc : z.ok p s m = true) (hin : z.enter (p.full row)) : Complete (p.full row) z := by
  have h' := Bool.and_eq_true_iff.mp hc
  let f : Moments ℝ := ⟨0,0,0⟩
  exact ⟨hin,fun _ hu => h.applies h'.1 (MeshWords.bounds hm h'.2 f f) hu⟩

end Sharp.Windows.StripDP.Poly
