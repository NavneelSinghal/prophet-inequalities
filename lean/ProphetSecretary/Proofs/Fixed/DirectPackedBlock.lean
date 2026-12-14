module

public import ProphetSecretary.Proofs.Fixed.DirectPackedStream

/-! The grid is traversed from right to left. At each edge both streams
advance and one comparison proves the bound for all ranks in the block. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.PackedRank
open IID.Middle PackedOrder Table DirectCheck
set_option exponentiation.threshold 512

def goodBlock (n k stride m target extra : ℕ) :
    ℕ → List ℕ → Stream → Stream → Bool
  | _, [], _, _ => true
  | i, d::ds, s, t =>
    let x := i*stride
    let u := s.next x
    let v := t.next x
    mark n k i x m d target extra (raw u v x) &&
      goodBlock n k stride m target extra (i-1) ds u v

inductive Debits (g : Grid) : ℕ → List ℕ → Prop
  | zero {d : ℕ} (h : g.edgeLoss 0 = d) (hd : d ≤ S) : Debits g 0 [d]
  | succ {d i : ℕ} {ds} (h : g.edgeLoss (i+1) = d) (hd : d ≤ S)
      (tail : Debits g i ds) : Debits g (i+1) (d::ds)

def rates (l : ℤ) (w : Witness) (start j : ℕ) := atRank l w.n (start+j)

structure Inputs (g : Grid) (l a : ℤ) (w : Witness) (n k stride start : ℕ)
    (target extra : ℕ → ℕ) : Prop where
  grid : g.ok = true
  size : g.n = 2^k
  bits : k ≤ 10
  exactStep : 2^k * stride = S
  positive : 0 < stride
  edge : ∀ i ≤ g.n, g.edge i = ↑(i*stride)
  times : 0 < w.m
  limit : w.m ≤ 200
  ranks : 0 < w.n
  mid : 2*(w.m:ℤ)*step w.m = Q.scale
  time : ∀ j < n, timeOK l a (rates l w start j) w.m = true
  corr : ∀ j < n, (extra j:ℤ) = (correctionTerm (rates l w start j)).lo + Q.scale
  bounds : ∀ j < n, target j ≤ 2*S ∧ extra j ≤ 2*S

variable {g : Grid} {l a : ℤ} {w : Witness} {n k stride start : ℕ} {target extra : ℕ → ℕ}

def Lower (hg : g.ok = true) (l a : ℤ) (w : Witness) (start i j t : ℕ) :=
  Q.val ((t:ℤ)-Q.scale) ≤
    timeValue (Q.val l) (Q.val a) (node (Q.val l) w.n (start+j)) ((g.cells hg).edge i) w.m -
      (g.cells hg).D ((g.cells hg).edge i)

theorem Inputs.here (p : Inputs g l a w n k stride start target extra)
    {i d : ℕ} {u v : Stream} (hi : i ≤ g.n) (hd : g.edgeLoss i = d) (hs : d ≤ S)
    (hu : Valid n (rates l w start) (streamTags Sweep.first l a w.m) (i*stride) u)
    (hv : Valid n (rates l w start) (streamTags Sweep.second l a w.m) (i*stride) v)
    (hc : mark n k i (i*stride) w.m d (pack (2^320) n target) (pack (2^320) n extra)
      (raw u v (i*stride)) = true) :
    ∀ j < n, Lower p.grid l a w start i j (target j) := by
  obtain ⟨f,hf,hb⟩ := raw_le hu hv
  rw [hf] at hc
  have hik : i ≤ 1024 := (hi.trans_eq p.size).trans (Nat.pow_le_pow_right (by decide) p.bits)
  have im := p.limit
  have he (j) (hj : j < n) : i * extra j < 2^144 :=
    lt_of_le_of_lt (Nat.mul_le_mul hik (p.bounds j hj).2) (by decide)
  have ha (j) (hj : j < n) : S*w.m*(target j + d) < 2^319 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left S im)
      (Nat.add_le_add (p.bounds j hj).1 hs)) (by decide)
  have hz (j) (hj : j < n) :
      f j + S*w.m*(i*extra j / 2^k + (S-i*stride)) < 2^319 := by
    have h₁ := (hb j hj).1.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (S*S) im))
    have h₂ := (Nat.div_le_self (i*extra j) (2^k)).trans (he j hj).le
    exact lt_of_le_of_lt (Nat.add_le_add h₁ (Nat.mul_le_mul (Nat.mul_le_mul_left S im)
      (Nat.add_le_add h₂ (Nat.sub_le S (i*stride))))) (by decide)
  intro j hj
  have h₀ := Q.exact_holds Q.scale
  have h₁ := (atRank_holds l p.ranks (start+j)).neg.ex
    (Bool.and_eq_true_iff.mp (p.time j hj)).1
  have h₂ := cp_holds.mul (h₀.sub h₁)
  have hgain := (hb j hj).2
  refine grid_le p.grid p.times p.ranks p.mid (p.time j hj) hi p.size p.exactStep p.positive
    (p.edge i hi) hd (p.corr j hj) (Q.val_le.mp (h₂.1.trans h₂.2)) ?_
    (mark_le p.bits he ha hz hc j hj)
  rw [p.edge i hi]
  exact hgain

theorem Inputs.block (p : Inputs g l a w n k stride start target extra)
    {ds us vs ps qs : List ℕ} (hd : Debits g g.n ds)
    (hu : Aligned n (rates l w start) us ps (streamTags Sweep.first l a w.m))
    (hv : Aligned n (rates l w start) vs qs (streamTags Sweep.second l a w.m))
    (hc : goodBlock n k stride w.m (pack (2^320) n target) (pack (2^320) n extra)
      g.n ds ⟨0,0,us,ps⟩ ⟨0,0,vs,qs⟩ = true) :
    ∀ i ≤ g.n, ∀ j < n, Lower p.grid l a w start i j (target j) := by
  suffices aux : ∀ {z ds s t}, Debits g z ds → z ≤ g.n →
      Valid n (rates l w start) (streamTags Sweep.first l a w.m) (z*stride) s →
      Valid n (rates l w start) (streamTags Sweep.second l a w.m) (z*stride) t →
      goodBlock n k stride w.m (pack (2^320) n target) (pack (2^320) n extra)
        z ds s t = true → ∀ i ≤ z, ∀ j < n, Lower p.grid l a w start i j (target j) from
    aux hd le_rfl (hu.start _) (hv.start _) hc
  intro z ds s t h
  induction h generalizing s t with
  | zero h hd =>
    intro hz hs ht check i hi
    rw [Nat.eq_zero_of_le_zero hi]
    rw [goodBlock] at check
    exact p.here hz h hd hs.next ht.next (Bool.and_eq_true_iff.mp check).1
  | @succ d z ds h hd tail ih =>
    intro hz hs ht check i hi
    rw [goodBlock] at check
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp check
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact p.here hz h hd hs.next ht.next h₁
    have hl := Nat.mul_le_mul_right stride (Nat.le_succ z)
    exact ih ((Nat.le_succ z).trans hz) (hs.next.lower hl) (ht.next.lower hl)
      h₂ i (Nat.le_of_lt_succ hi)

end Sharp.Fixed.Cert.Direct.PackedRank
