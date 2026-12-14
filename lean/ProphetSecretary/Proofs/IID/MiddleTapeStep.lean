module

public import ProphetSecretary.Proofs.IID.MiddleTape
public import ProphetSecretary.Proofs.IID.MiddleChain

/-! Replay a Taylor step from separately checked coefficient arrays.
The arrays replace only the two calls to compute. In particular the
velocity, regularity, and endpoint containment tests are unchanged. -/

@[expose] public section
namespace Sharp.IID.Middle.Model

variable {n : ℕ}

def Step.replay (s : Step n) (a : Point n) (F : Field n) (c w : Tape n) : Bool :=
  let center := c.series s.order
  let whole := w.series (s.order+1)
  decide (a.t < s.next.t) && (List.finRange n).all fun i =>
    Expr.ok (s.T a) s.whole (F i) && Expr.ok (Q.exact a.t) a.box (F i) &&
    (a.box i).subset (s.whole i) &&
    ((a.box i).add ((s.dt a).mul (s.velocities a F i))).subset (s.whole i) &&
    (Series.endpoint s.order (center i) (whole i) (s.dt a)).subset (s.next.box i)

theorem Step.replay_sound {s : Step n} {a : Point n} {F : Field n} {c w : Tape n}
    (hc : ∀ j ≤ s.order, c.check F (Q.exact a.t) a.box j = true)
    (hw : ∀ j ≤ s.order+1, w.check F (s.T a) s.whole j = true)
    (h : s.replay a F c w = true) : s.test a F = true := by
  unfold Step.test Step.finish
  rw [Tape.correct hc, Tape.correct hw]
  exact h

theorem single_chain {s : Step n} {a : Point n} {F : Field n} {U : Box n}
    (h : s.test a F = true) (hs : boxSubset s.whole U = true) :
    chain F U s.next a [s] = true := by
  have hrefl : boxSubset s.next.box s.next.box = true := by
    apply List.all_eq_true.mpr
    intro i _
    simp [Q.subset]
  simp [chain,h,hs,hrefl]

end Sharp.IID.Middle.Model
