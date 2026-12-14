module

public import ProphetSecretary.Proofs.Fixed.DirectSweep
public import ProphetSecretary.Proofs.Fixed.CertFastExp

/-! Specialize the fixed series before checking the two time streams
and the rank-dependent weights. These definitions compute the same
integer scores as the running sums. -/
@[expose] public section
namespace Sharp.Fixed.Cert.Direct.Sweep
open IID.Middle Table

def fastFirst : {f : ℤ → ℤ → ℤ → Tag // ∀ l a t, first l a t = f l a t} := by
  refine' ⟨_,?_⟩
  swap
  intro l a t
  simp only [first,uBox,Fast.ex_eq]
  rfl

def fastSecond : {f : ℤ → ℤ → ℤ → Tag // ∀ l a t, second l a t = f l a t} := by
  refine' ⟨_,?_⟩
  swap
  intro l a t
  simp only [second,vBox,Fast.ex_eq]
  rfl

def fastOrder (l a : ℤ) (m : ℕ) :=
  let ts := ((List.range m).map (stamp m)).reverse
  combine (2*m) (ts.map (fastFirst.val l a)) (ts.map (fastSecond.val l a))

def fastProbe (ρ : Q) (p : Tag) : Probe :=
  ⟨p.y, max 0 (((Fast.ex (wt ρ p.t)).mul (Q.exact p.w)).lo)⟩

def fastScore (g : Grid) (l a : ℤ) (w : Witness) (j : ℕ) :=
  let ρ := atRank l w.n j
  row g w.m (correctionTerm ρ) g.n ⟨0,0,(fastOrder l a w.m).map (fastProbe ρ)⟩

theorem order_eq (l a : ℤ) (m : ℕ) : order l a m = fastOrder l a m := by
  unfold order fastOrder
  rw [funext (fastFirst.property l a),funext (fastSecond.property l a)]

theorem probe_eq (ρ : Q) : Tag.probe ρ = fastProbe ρ := by
  funext p
  simp only [Tag.probe,fastProbe,Fast.ex_eq]

theorem score_eq (g : Grid) (l a : ℤ) (w : Witness) (j : ℕ) :
    score g l a w j = fastScore g l a w j := by
  simp only [score,fastScore,order_eq,probe_eq]

end Sharp.Fixed.Cert.Direct.Sweep
