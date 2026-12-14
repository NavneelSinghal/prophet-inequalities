module

public import ProphetSecretary.Proofs.Windows.StripMomentReceipt

/-! Carry just the five previous weights and four rounded powers through
the 25 orders. This avoids unfolding the full recursive definitions at
every order when checking concrete receipt data. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Fast
open Strip

def dot5 (z h : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (dot5 z h w k)
      (Nat.mul (w k) (spread z (Nat.mul 96 (Nat.sub h k))))

def five (a b c d e : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def item (ds z w q h : ℕ) (ws : ℕ → ℕ) (mid left lo hi : ℕ) :=
  let s := dot5 z h ws (min (h+1) 5)
  let t := Nat.add (Nat.div (low s) 1000000000000) (Nat.div mid 4000)
  let u := Nat.add (up (Nat.add (middle s)
    (Nat.mul (Nat.sub 1000000000000 (high s)) (read48 z 48))) 1000000000000)
    (up (Nat.mul left ds) (if h = 0 then 32000000000000000 else 64000000000000000))
  Nat.beq (read48 w (Nat.mul 96 h)) t &&
  Nat.beq (read48 w (Nat.add (Nat.mul 96 h) 48)) u &&
  Nat.beq (read40 q (Nat.mul 80 h)) (Nat.div (Nat.mul t lo) 1000000000000000) &&
  Nat.beq (read40 q (Nat.add (Nat.mul 80 h) 40)) (up (Nat.mul u hi) 1000000000000000)

def next (x y a b : ℕ) :=
  Nat.div (Nat.add (Nat.mul a x) (Nat.mul b (Nat.sub y x))) y

def walk (x y m ds z w q : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => true
  | n+1, h, a, b, c, d, e, mid, left, lo, hi =>
    item ds z w q h (five a b c d e) mid left lo hi &&
    walk x y m ds z w q n (Nat.add h 1)
      (next x y a 0) (next x y b a) (next x y c b) (next x y d c) (next x y e d)
      (Nat.div (Nat.mul mid m) (Nat.mul 4 y)) (up (Nat.mul left (Nat.sub y x)) y)
      (Nat.div (Nat.mul lo y) 8000000000000) (up (Nat.mul hi y) 8000000000000)

def allOrders (x y m ds z w q : ℕ) :=
  let v := 1000000000000
  walk x y m ds z w q 25 0 v 0 0 0 0 v v v v

def check (s : Receipt) (p : Input) (i : ℕ) :=
  let j := Nat.add i 1
  decide ((s.P j : ℤ) = s.P i + (p.d.L i + p.d.L j)) &&
  decide ((s.D j : ℤ) = s.D i + p.weight i) &&
  allOrders (s.P i) (s.P j) (Nat.add (ordinate p i) (Nat.mul 3 (ordinate p j)))
    (Nat.add (s.D i) (s.D j)) (s.z i) (s.z j) (s.q j)

variable {x y m ds z w q : ℕ}

private theorem dot_eq (x y z h k : ℕ) (hk : k ≤ 5) :
    let ws := weights x y h
    dot5 z h (five (ws 0) (ws 1) (ws 2) (ws 3) (ws 4)) k = partialDot z x y h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he (f : ℕ → ℕ) : five (f 0) (f 1) (f 2) (f 3) (f 4) k = f k := by
      match k with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _+5 => omega
    dsimp only
    rw [dot5,partialDot,ih (by omega),he]

private theorem walk_sound (n h : ℕ) :
    let ws := weights x y h
    walk x y m ds z w q n h (ws 0) (ws 1) (ws 2) (ws 3) (ws 4)
      (powDown m (4*y) h) (powUp (y-x) y h)
      (powDown y 8000000000000 h) (powUp y 8000000000000 h) = true →
    Span (orderOK x y m ds z w q) h (h+n) := by
  induction n generalizing h with
  | zero => intro _ _ i hl hu; omega
  | succ n ih =>
    intro ws ok i hl hu
    rw [walk,Bool.and_eq_true] at ok
    rcases hl.eq_or_lt with rfl|hlt
    · have he := ok.1
      unfold item at he
      unfold ws at he
      rw [dot_eq _ _ _ _ _ (min_le_right _ _)] at he
      exact he
    · exact ih (h+1) ok.2 i hlt (by omega)

theorem sound {s : Receipt} {p : Input} {l r : ℕ}
    (h : Span (check s p) l r) : Span (s.check p) l r := by
  intro i hl hu
  have hc := h i hl hu
  simp only [Receipt.check,check,Bool.and_eq_true] at hc ⊢
  refine ⟨hc.1,?_⟩
  simp only [spanOK,List.all_eq_true,List.mem_range']
  rintro j ⟨k,hk,hj⟩
  exact walk_sound 25 0 hc.2 j (Nat.zero_le _) (by omega)

end Sharp.Windows.StripDP.PackedMoment.Fast
