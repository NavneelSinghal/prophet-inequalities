module

public import ProphetSecretary.Proofs.Windows.StripExactPoint
public import ProphetSecretary.Proofs.Windows.StripExactLine
public import ProphetSecretary.Proofs.Windows.StripExactShape

/-! A rational witness for a portion of the remaining-mass interval.
The contact point used for a supporting line in the mass coordinate
need never be optimal. It need only lie in the interval and pass both
endpoint tests. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact

structure Contact where
  u : ℚ
  a : ℚ
  d : ℚ

inductive Support where
  | none
  | one (t : Point) (f : Contact)
  | two (t : Point) (f g : Contact)

namespace Support

def test1 (n : Node) (t : Point) (f : Contact) (r : ℚ) : ℚ :=
  t.v n+n.slope t.r*(r-t.r)+f.a*t.eL*(1+n.b*n.slope t.r*(r-t.r))-r-f.d

def test2 (n : Node) (t : Point) (f g : Contact) (r : ℚ) : ℚ :=
  let u := (g.d-f.d)/(g.a-f.a)
  t.v n+n.slope t.r*(r-t.r)+f.a*u-f.d-u*(t.r+(1-n.b*n.slope t.r*t.r)*(r-t.r))/t.eL

def ok (T : Trans) (n : Node) (l h : Point) : Support → Bool
  | .none => decide (h.qh ≤ n.y)
  | .one t f =>
    t.ok n T && n.lineOK f.u f.a f.d && decide (f.a ≤ l.ql ∧ l.r ≤ t.r ∧ t.r ≤ h.r ∧
      0 ≤ min (test1 n t f l.r) (test1 n t f h.r))
  | .two t f g =>
    t.ok n T && n.lineOK f.u f.a f.d && n.lineOK g.u g.a g.d &&
    decide ((f.a ≤ l.ql ∨ f.d = 0) ∧ h.qh ≤ g.a ∧ f.a < g.a ∧ f.d ≤ g.d ∧
      l.r ≤ t.r ∧ t.r ≤ h.r ∧ 0 ≤ min (test2 n t f g l.r) (test2 n t f g h.r))

variable {T : Trans} {n : Node} {G : ℝ} {U Uc : Fn} {l h : Point} {r : ℝ}

theorem sound (hs : n.Shape) (he : n.Samples G U Uc)
    (hl : (n.y:ℝ) ≤ l.r) (hh : (h.r:ℝ) ≤ 1) (hr : r ∈ Icc (l.r:ℝ) h.r)
    (vl : l.Valid n) (vh : h.Valid n) {x : Support} (hx : x.ok T n l h = true) :
    Potential.Safe n.y n.b n.k n.H n.A (Profile.gap G n.y U Uc) r := by
  cases x with
  | none =>
    simp only [ok,decide_eq_true_eq] at hx
    exact Potential.Shape.safe_none hs hl hh hr (Strip.Samples.empty he)
      (vh.right.trans (Rat.cast_le.mpr hx))
  | one t f =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨⟨ht,hf⟩,hq,htl,hth,htest⟩ := hx
    have vt := Point.sound hs ht
    refine Potential.Shape.safe_one hs hl hh hr (Node.line_sound he hf)
      ((Rat.cast_le.mpr hq).trans vl.left) ⟨Rat.cast_le.mpr htl,Rat.cast_le.mpr hth⟩
      vt.lower vt.positive vt.exp ?_
    have hcast := (Rat.cast_le (K := ℝ)).mpr htest
    simp only [test1,Rat.cast_min,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_zero,
      Rat.cast_one,Node.slope_cast] at hcast
    exact hcast
  | two t f g =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨⟨⟨ht,hf⟩,hg⟩,hq,hq',ha,hd,htl,hth,htest⟩ := hx
    have vt := Point.sound hs ht
    refine Potential.Shape.safe_two hs hl hh hr (Node.line_sound he hf) (Node.line_sound he hg)
      ?_ (vh.right.trans (Rat.cast_le.mpr hq')) (Rat.cast_lt.mpr ha) (Rat.cast_le.mpr hd)
      ⟨Rat.cast_le.mpr htl,Rat.cast_le.mpr hth⟩ vt.lower vt.positive vt.exp ?_
    · rcases hq with hq|hq
      · exact Or.inl ((Rat.cast_le.mpr hq).trans vl.left)
      · exact Or.inr (by rw [hq,Rat.cast_zero])
    · have hcast := (Rat.cast_le (K := ℝ)).mpr htest
      simp only [test2,Rat.cast_min,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
        Rat.cast_zero,Rat.cast_one,Node.slope_cast] at hcast
      exact hcast

end Support
end Sharp.Windows.Strip.Exact
