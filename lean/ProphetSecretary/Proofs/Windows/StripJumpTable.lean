module

public import ProphetSecretary.Proofs.Windows.StripTimeHinge
public import ProphetSecretary.Proofs.Windows.StripEndpointArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Prefixes for the two time surcharges. Positions use units of 1/88000.
A prefix records a sum over indices strictly below its argument. Both
tables include the initial slope at index zero. It cancels out of the
positive range and has zero second moment. -/

@[expose] public section
open Set
namespace Sharp.Windows.Strip.TimeHinge
open StripChord StripDP
abbrev Idx := ℕ ⊕ ℕ

def pos : Idx → ℕ := Sum.elim (fun i => 22*i) (fun j => 4000*j)

def diff (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | i+1 => f (i+1)-f i

def slopeJump (p : Input) : Idx → ℤ := Sum.elim (diff p.weight)
  (diff fun j => 22*(p.charge (j+1)-p.charge j))

def plus (p : Input) (k : Idx) := max 0 (slopeJump p k)
def mass (p : Input) (k : Idx) := plus p k * (pos k:ℤ)^2
def loss (p : Input) (k : Idx) := min 0 (slopeJump p k) * (pos k:ℤ)^2

structure Prefix where
  w : ℕ → ℤ
  v : ℕ → ℤ

def stepOK (s : ℕ → ℤ) (f : ℕ → ℤ) (i : ℕ) := decide (s (i+1) = s i + f i)

structure Prefix.Valid (s : Prefix) (f : Idx → ℤ) : Prop where
  zero : s.w 0 = 0 ∧ s.v 0 = 0
  weight : ∀ i < 4000, stepOK s.w (fun j => f (.inl j)) i = true
  charge : ∀ i < 22, stepOK s.v (fun j => f (.inr j)) i = true

/-- All indices with 1000*pos < x. -/
def Prefix.read (s : Prefix) (x : ℕ) :=
  s.w (min 4000 ((x+21999)/22000)) + s.v (min 22 ((x+3999999)/4000000))

def Prefix.range (s : Prefix) (l h : ℕ) := s.read (max l h) - s.read l

private theorem prefix_eq {n : ℕ} {s f : ℕ → ℤ} (hz : s 0 = 0)
    (hs : ∀ i < n, stepOK s f i = true) {c : ℕ} (hc : 0 < c) (x : ℕ) :
    s (min n ((x+(c-1))/c)) =
      ∑ i ∈ Finset.range n, if c*i < x then f i else 0 := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih (fun i hi => hs i (by omega))]
    have h := hs n (by omega)
    simp only [stepOK,decide_eq_true_eq] at h
    have hcut : c*n < x ↔ n+1 ≤ (x+(c-1))/c := by
      rw [Nat.le_div_iff_mul_le hc, Nat.succ_mul, Nat.mul_comm n]
      omega
    split
    next ht =>
      rw [min_eq_left (hcut.mp ht),min_eq_left (Nat.le_of_succ_le (hcut.mp ht)),h]
    next ht =>
      have he := mt hcut.mpr ht
      rw [min_eq_right (by omega : (x+(c-1))/c ≤ n+1),
        min_eq_right (by omega : (x+(c-1))/c ≤ n),add_zero]

theorem Prefix.Valid.read_eq {s : Prefix} {f : Idx → ℤ} (hs : s.Valid f) (x : ℕ) :
    s.read x = ∑ i ∈ indices, if 1000*pos i < x then f i else 0 := by
  rw [indices, Finset.sum_disjSum]
  have hw := prefix_eq hs.zero.1 hs.weight (c:=22000) (by decide) x
  have hv := prefix_eq hs.zero.2 hs.charge (c:=4000000) (by decide) x
  simp only [pos,Sum.elim_inl,Sum.elim_inr,← mul_assoc]
  exact congrArg₂ (· + ·) hw hv

theorem Prefix.Valid.range_eq {s : Prefix} {f : Idx → ℤ} (hs : s.Valid f) (l h : ℕ) :
    s.range l h = ∑ i ∈ indices, if l ≤ 1000*pos i ∧ 1000*pos i < h then f i else 0 := by
  rw [Prefix.range,hs.read_eq,hs.read_eq,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

structure Table where
  P : Prefix
  D : Prefix
  N : Prefix

structure Table.Valid (s : Table) (p : Input) : Prop where
  P : s.P.Valid (plus p)
  D : s.D.Valid (mass p)
  N : s.N.Valid (loss p)

def positive (s : Prefix) (a n j : ℕ) := s.range (22*a*(1000-j)+1) (22000*n)
def negative (s : Prefix) (a n j : ℕ) := s.range (22*n*(1000-j)) (22000*a+1)
def Table.Dval (s : Table) (a n j : ℕ) := (positive s.D a n j + negative s.N a n j).toNat
def Table.Pval (s : Table) (a n j : ℕ) := (positive s.P a n j).toNat

noncomputable section
variable {p : Input} {s : Table} {a n j i : ℕ}

theorem pos_eq (k : Idx) : knot k = (pos k:ℝ)/88000 := by
  cases k <;> simp only [knot,pos,Sum.elim_inl,Sum.elim_inr] <;> push_cast <;> ring

theorem jump_eq (k : Idx) : changeAt p k = (slopeJump p k:ℝ)/S := by
  cases k with
  | inl i =>
    cases i <;> simp only [changeAt,slopeJump,Sum.elim_inl,diff,jump,scaled]
    push_cast
    ring
  | inr i =>
    cases i <;> simp only [changeAt,slopeJump,Sum.elim_inr,diff,jump,scaled] <;>
      push_cast <;> ring

private theorem cuts (k : Idx) (hj : j ≤ 1000) :
    (possible (tick a) (tick n) (1-j/1000) (knot k) ↔
      22*a*(1000-j)+1 ≤ 1000*pos k ∧ 1000*pos k < 22000*n) ∧
    (certain (tick a) (tick n) (1-j/1000) (knot k) ↔
      22*n*(1000-j) ≤ 1000*pos k ∧ 1000*pos k < 22000*a+1) := by
  have h₁ (m : ℕ) : (1-(j:ℝ)/1000)*tick m < knot k ↔
      22*m*(1000-j) < 1000*pos k := by
    rw [← Nat.cast_lt (α:=ℝ),pos_eq,tick]
    push_cast [Nat.cast_sub hj]
    constructor <;> intro H <;> linarith only [H]
  have h₂ (m : ℕ) : knot k < tick m ↔ 1000*pos k < 22000*m := by
    rw [← Nat.cast_lt (α:=ℝ),pos_eq,tick]
    push_cast
    constructor <;> intro H <;> linarith only [H]
  have h₃ : (1-(j:ℝ)/1000)*tick n ≤ knot k ↔ 22*n*(1000-j) ≤ 1000*pos k := by
    rw [← Nat.cast_le (α:=ℝ),pos_eq,tick]
    push_cast [Nat.cast_sub hj]
    constructor <;> intro H <;> linarith only [H]
  have h₄ : knot k ≤ tick a ↔ 1000*pos k ≤ 22000*a := by
    rw [← Nat.cast_le (α:=ℝ),pos_eq,tick]
    push_cast
    constructor <;> intro H <;> linarith only [H]
  constructor
  · rw [possible,h₁,h₂]
    rfl
  · rw [certain,h₃,h₄,Nat.lt_succ_iff]

private theorem plus_eq (k : Idx) :
    max 0 (changeAt p k) = (plus p k:ℝ)/S := by
  rw [jump_eq,plus,Int.cast_max,Int.cast_zero]
  rcases le_total 0 (slopeJump p k:ℝ) with h|h
  · rw [max_eq_right h,max_eq_right (div_nonneg h S_pos.le)]
  · rw [max_eq_left h,max_eq_left (div_nonpos_of_nonpos_of_nonneg h S_pos.le),zero_div]

private theorem minus_eq (k : Idx) :
    min 0 (changeAt p k) = (↑(min 0 (slopeJump p k)) : ℝ)/S := by
  rw [jump_eq,Int.cast_min,Int.cast_zero]
  rcases le_total 0 (slopeJump p k:ℝ) with h|h
  · rw [min_eq_left h,min_eq_left (div_nonneg h S_pos.le),zero_div]
  · rw [min_eq_right h,min_eq_right (div_nonpos_of_nonpos_of_nonneg h S_pos.le)]

theorem Table.Valid.hp (hs : s.Valid p) (hj : j ≤ 1000) :
    (∑ k ∈ indices, potential (tick a) (tick n) (1-j/1000) (knot k) (changeAt p k)) ≤
      (s.Pval a n j:ℝ)/S := by
  have h : (positive s.P a n j:ℝ) ≤ (s.Pval a n j:ℝ) := by
    unfold Pval
    exact_mod_cast Int.self_le_toNat _
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h S_pos.le)
  rw [positive,hs.P.range_eq,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold potential
  rw [plus_eq, (cuts (a:=a) (n:=n) k hj).1]
  split <;> simp

theorem Table.Valid.hd (hs : s.Valid p) (hj : j ≤ 1000) :
    (∑ k ∈ indices, moment (tick a) (tick n) (1-j/1000) (knot k) (changeAt p k)) ≤
      (s.Dval a n j:ℝ)/(S*4000^2*22^2) := by
  have h : ((positive s.D a n j + negative s.N a n j : ℤ):ℝ) ≤ (s.Dval a n j:ℝ) := by
    unfold Dval
    exact_mod_cast Int.self_le_toNat _
  have hp := S_pos
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity))
  rw [positive,negative,hs.D.range_eq,hs.N.range_eq,← Finset.sum_add_distrib,
    Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold moment potential
  rw [plus_eq,minus_eq,(cuts (a:=a) (n:=n) k hj).1,(cuts (a:=a) (n:=n) k hj).2,pos_eq]
  unfold mass loss
  split_ifs <;> push_cast <;> ring

end

/-- One proposed price line. Signed first and last prices are in
trillionths to include the probability-dependent lift exactly. The
unsigned surcharge remains in billionths. The end index n is e-1. -/
structure Quote where
  first : ℤ
  last : ℤ
  fee : ℕ

def Quote.check (q : Quote) (p : Input) (areas : Endpoint.Sums) (s : Table) (a n j : ℕ) :=
  decide (a ≤ n ∧ n < 4000 ∧ j ≤ 1000) &&
  Endpoint.check areas p a j (q.first+1000*q.fee) &&
  Endpoint.check areas p n j (q.last+1000*q.fee) &&
  costOK a n j (s.Dval a n j) (s.Pval a n j) q.fee

noncomputable def Quote.ends (q : Quote) := Endpoint.linePrice q.first q.last

theorem Quote.sound {p : Input} {row : Row} {s : Table} {areas : Endpoint.Sums}
    {q : Quote} {a n j i : ℕ} {u : ℝ} (mesh : (p.full row).valid)
    (hs : s.Valid p) (hA : areas.Valid p) (hc : q.check p areas s a n j = true)
    (ha : a ≤ i) (hi : i ≤ n)
    (he : tick i = line u (tick a) (tick n)) (hu : u ∈ Icc (0:ℝ) 1) :
    q.ends.eval u ≤ Grid.J (p.full row) (tick i) (j/1000) := by
  simp only [Quote.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨han,hn,hj⟩,h₀⟩,h₁⟩,hf⟩ := hc
  refine Endpoint.line_bound mesh hA (han.trans_lt hn) hn hj h₀ h₁ hu ?_
  rw [Int.cast_natCast]
  rcases han.eq_or_lt with h|h
  · subst n
    have h' := ha.antisymm hi
    subst i
    change line u (Grid.J _ (tick a) _) (Grid.J _ (tick a) _) - _ ≤ _
    have hp := div_nonneg (Nat.cast_nonneg (α:=ℝ) q.fee) S_pos.le
    unfold line
    linarith only [hp]
  exact surcharge mesh ha hi h hn hj he hu (hs.hd hj) (hs.hp hj) hf

end Sharp.Windows.Strip.TimeHinge
