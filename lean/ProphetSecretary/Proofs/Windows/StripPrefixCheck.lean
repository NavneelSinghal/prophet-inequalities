module

public import ProphetSecretary.Proofs.Windows.StripSum

/-! Integer receipts for the trapezoid, midpoint and loss sums used in
the distinguished prefix. The three arrays need no correctness assumption
beyond the entrywise rational tests. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord StripDP

def star (p : Input) : ℚ := p.starIndex/4000
def trap (p : Input) (i k : ℕ) := (1/z p.d.L i k + 1/z p.d.L i (k+1))/2
def rect (p : Input) (j k : ℕ) := 1/mid p.d.L j k
def loss (p : Input) (i j k : ℕ) :=
  (height p.weight j-middleH p.weight k)/mid p.d.L i k

structure Bracket where
  i : ℕ
  j : ℕ
  a : ℕ → ℤ
  b : ℕ → ℤ
  c : ℕ → ℤ

def Bracket.ok (v : Bracket) (p : Input) (t : ℤ) := decide (
  v.i ≤ v.j ∧ v.j ≤ 4000 ∧ 0 < z p.d.L v.i 0 ∧
  avg v.a v.i ≤ star p ∧ star p ≤ avg v.b v.j ∧
  star p*height p.weight v.j-avg v.c v.i ≤ (t:ℚ)/S)

theorem star_eq (p : Input) (r : Row) : (p.full r).star = (star p:ℝ) := by
  change (p.starIndex:ℝ)/4000 = _
  rw [star]; push_cast; rfl

theorem prefix_bound {p : Input} {r : Row} {t : ℤ} {v : Bracket}
    (ha : (p.full r).valid) (h : v.ok p t = true)
    (ht : Span (upperItem (trap p v.i) v.a) 0 v.i)
    (hr : Span (lowerItem (rect p v.j) v.b) 0 v.j)
    (hl : Span (lowerItem (loss p v.i v.j) v.c) 0 v.i) :
    PrefixTest (p.full r) ((t:ℝ)/S) := by
  obtain ⟨hij,hj,hz,h₁,h₂,h₃⟩ := of_decide_eq_true h
  have hi := hij.trans hj
  right
  refine ⟨v.i,v.j,hij,hj,?_,?_,?_,?_⟩
  · rw [← WeightsMesh.node_zero (p.full r), z_L p r (Nat.zero_le _) hi,WeightsMesh.node_zero]
    exact_mod_cast hz
  · rw [star_eq,show (p.full r).m = 4000 from rfl,Nat.cast_ofNat]
    refine le_trans (le_of_eq ?_) ((upper_total ht).trans (Rat.cast_le.mpr h₁))
    apply congrArg (fun x : ℝ => x/4000)
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [z_L p r hk'.le hi,z_L p r hk' hi,trap]
    push_cast; rfl
  · intro _
    rw [star_eq,show (p.full r).m = 4000 from rfl,Nat.cast_ofNat]
    refine ((Rat.cast_le.mpr h₂).trans (lower_total hr)).trans_eq ?_
    apply congrArg (fun x : ℝ => x/4000)
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [mid_L p r ha (Finset.mem_range.mp hk) hj,rect]
    push_cast; rfl
  · rw [star_eq,H p r hj,show (p.full r).m = 4000 from rfl,Nat.cast_ofNat]
    have hh := (Rat.cast_le (K:=ℝ)).mpr h₃
    rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast] at hh
    refine le_trans (sub_le_sub_left ((lower_total hl).trans_eq ?_) _) hh
    apply congrArg (fun x : ℝ => x/4000)
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [H_mid p r (hk'.trans_le hi),mid_L p r ha hk' hi,loss]
    push_cast; rfl

end Sharp.Windows.Strip.GridCost
