module

public import ProphetSecretary.Proofs.Fixed.DirectSweepTime
public import ProphetSecretary.Proofs.Fixed.DirectCertData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Running sums for the direct comparison. Once a probe has been taken, its
linear contribution is a lower bound at every mark, whether or not its
price exceeds that mark. Thus the checking proof needs no hypothesis on
the sort order. Descending order is what makes the bound tight. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.Sweep
open IID.Middle DirectCheck Table

structure State where
  amount : ℤ
  weight : ℤ
  rest : List Probe

def State.line (s : State) (x : ℤ) := s.amount - s.weight*x

def advance (x A B : ℤ) : List Probe → State
  | [] => ⟨A,B,[]⟩
  | p :: ps => if x < p.y then advance x (A+p.w*p.y) (B+p.w) ps
               else ⟨A,B,p::ps⟩

def State.next (s : State) (x : ℤ) := advance x s.amount s.weight s.rest

def State.value (s : State) (x : ℤ) := s.line x + (s.rest.map (Probe.gain x)).sum

private theorem advance_le (x z : ℤ) (ps : List Probe) (A B : ℤ) :
    (advance z A B ps).value x ≤ (⟨A,B,ps⟩ : State).value x := by
  induction ps generalizing A B with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [advance]
    split
    · refine (ih _ _).trans ?_
      simp only [State.value,State.line,List.map_cons,List.sum_cons,Probe.gain]
      linarith only [le_max_right 0 (p.w * (p.y-x))]
    · exact le_rfl

theorem State.line_le (s : State) (x : ℤ) : s.line x ≤ s.value x := by
  apply le_add_of_nonneg_right
  have hn (ps : List Probe) : 0 ≤ (ps.map (Probe.gain x)).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (le_max_left _ _) ih
  exact hn _

def row (g : Grid) (m : ℕ) (extra : Q) : ℕ → State → ℤ
  | 0, s =>
    let x := g.edge 0
    total m extra x ((s.next x).line x) - g.edgeLoss 0
  | i+1, s =>
    let x := g.edge (i+1)
    let t := s.next x
    min (total m extra x (t.line x) - g.edgeLoss (i+1)) (row g m extra i t)

private theorem total_mono {m : ℕ} (hm : 0 < m) (e : Q) (x : ℤ) {a b : ℤ} (h : a ≤ b) :
    total m e x a ≤ total m e x b := by
  have hd : 0 < Q.scale * (m:ℤ) :=
    mul_pos (Int.cast_pos.mp Q.scale_pos) (Int.natCast_pos.mpr hm)
  exact add_le_add (Int.ediv_le_ediv hd h) le_rfl

theorem row_le (g : Grid) {m : ℕ} (hm : 0 < m) (e : Q) (s : State) {i k : ℕ}
    (hi : i ≤ k) :
    row g m e k s ≤ total m e (g.edge i) (s.value (g.edge i)) - g.edgeLoss i := by
  have down (s : State) (x z : ℤ) : (s.next z).value x ≤ s.value x :=
    advance_le x z s.rest s.amount s.weight
  have here (s : State) (x : ℤ) := total_mono hm e x
    (((s.next x).line_le x).trans (down s x x))
  induction k generalizing s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi,row]
    exact sub_le_sub (here s _) le_rfl
  | succ k ih =>
    rw [row]
    rcases Nat.eq_or_lt_of_le hi with he|ht
    · rw [he]
      exact (min_le_left _ _).trans (sub_le_sub (here s _) le_rfl)
    · exact (min_le_right _ _).trans ((ih _ (Nat.le_of_lt_succ ht)).trans
        (sub_le_sub (total_mono hm e _ (down s _ _)) le_rfl))

def score (g : Grid) (l a : ℤ) (w : Witness) (j : ℕ) :=
  let ρ := atRank l w.n j
  row g w.m (correctionTerm ρ) g.n ⟨0,0,(order l a w.m).map (Tag.probe ρ)⟩

theorem score_le {g : Grid} {l a : ℤ} {w : Witness}
    (hg : g.ok = true) (hm : 0 < w.m) (hn : 0 < w.n)
    (he : 2*(w.m:ℤ)*step w.m = Q.scale)
    {j i : ℕ} (ht : timeOK l a (atRank l w.n j) w.m = true) (hi : i ≤ g.n) :
    Q.val (score g l a w j) ≤
      timeValue (Q.val l) (Q.val a) (node (Q.val l) w.n j) ((g.cells hg).edge i) w.m -
        (g.cells hg).D ((g.cells hg).edge i) := by
  unfold score
  dsimp only
  refine (Q.val_le.mpr (row_le g hm _ _ hi)).trans ?_
  rw [val_sub]
  simp only [State.value,State.line,zero_mul,sub_zero,zero_add]
  exact sub_le_sub (time_le hm he (atRank_holds l hn j) ht _) (g.debit hg hi)

end Sharp.Fixed.Cert.Direct.Sweep
