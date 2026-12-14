module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Parallel comparisons of natural numbers. With w payload bits, the
guard is bit w in each of the (w+1)-bit fields, starting at the low end.
The two inputs to the comparison may be arbitrary packed sums, provided
each of their resulting coefficients fits in w bits. -/

@[expose] public section
namespace Sharp.PackedOrder

def pack (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * pack B n (fun i => f (i+1))

variable {B n w : ℕ} {a b : ℕ → ℕ}

theorem pack_congr (h : ∀ i < n, a i = b i) : pack B n a = pack B n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (Nat.zero_lt_succ n), ih (a := fun i => a (i+1))
      (b := fun i => b (i+1)) (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]

theorem pack_add (B n : ℕ) (a b : ℕ → ℕ) :
    pack B n a + pack B n b = pack B n (fun i => a i + b i) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, pack, ← ih (fun i => a (i+1)) (fun i => b (i+1))]
    ring

theorem pack_mul (B n c : ℕ) (a : ℕ → ℕ) :
    c * pack B n a = pack B n (fun i => c * a i) := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, ← ih (fun i => a (i+1))]
    ring

/-- An AND equality on entire words implies the coefficient inequalities
when the second word is used as the mask. -/
theorem and_sound (ha : ∀ i < n, a i < 2^w) (hb : ∀ i < n, b i < 2^w)
    (h : pack (2^w) n a &&& pack (2^w) n b = pack (2^w) n b) :
    ∀ i < n, b i ≤ a i := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have h₀ := ha 0 (Nat.zero_lt_succ n)
    have h₁ := hb 0 (Nat.zero_lt_succ n)
    rw [pack, pack] at h
    intro i hi
    cases i with
    | zero =>
      have hm := congrArg (fun x => x % 2^w) h
      simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀,
        Nat.mod_eq_of_lt h₁] at hm
      exact hm ▸ (Nat.and_le_left (n := a 0) (m := b 0))
    | succ i =>
      have hd := congrArg (fun x => x / 2^w) h
      have hp : 0 < (2:ℕ)^w := Nat.pow_pos (by decide)
      simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h₀,
        Nat.div_eq_of_lt h₁, Nat.zero_add] at hd
      exact ih (a := fun j => a (j+1)) (b := fun j => b (j+1))
        (fun j hj => ha (j+1) (Nat.succ_lt_succ hj))
        (fun j hj => hb (j+1) (Nat.succ_lt_succ hj)) hd i (Nat.lt_of_succ_lt_succ hi)

def cmp (x y guard : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add guard y) x) guard) guard

/-- Adding the guard before subtraction prevents borrowing from the next
field. Its bit is still set precisely when the subtrahend fits. -/
theorem cmp_sound (ha : ∀ i < n, a i < 2^w) (hb : ∀ i < n, b i < 2^w)
    (h : cmp (pack (2^(w+1)) n a) (pack (2^(w+1)) n b)
      (pack (2^(w+1)) n (fun _ => 2^w)) = true) :
    ∀ i < n, a i ≤ b i := by
  let B := (2:ℕ)^(w+1)
  let g := fun _ : ℕ => (2:ℕ)^w
  let d := fun i => g i + b i - a i
  have he : pack B n g + pack B n b = pack B n d + pack B n a := by
    rw [pack_add, pack_add]
    apply pack_congr
    intro i hi
    exact (Nat.sub_add_cancel ((ha i hi).le.trans (Nat.le_add_right _ _))).symm
  have hm : (pack B n g + pack B n b - pack B n a) &&& pack B n g = pack B n g :=
    Nat.eq_of_beq_eq_true h
  rw [he, Nat.add_sub_cancel] at hm
  have hB : B = 2^w * 2 := pow_succ _ _
  have hp : 0 < (2:ℕ)^w := Nat.pow_pos (by decide)
  have hg : ∀ i < n, g i < B := by intro i hi; unfold g; omega
  have hd : ∀ i < n, d i < B := by
    intro i hi
    have := hb i hi
    unfold d g
    omega
  intro i hi
  have hx := and_sound hd hg hm i hi
  unfold d g at hx
  omega

def digit (data bits i : ℕ) := (data >>> (bits*i)) &&& (2^bits-1)

def slice (data start bits n : ℕ) :=
  (data >>> (bits*start)) &&& (2^(bits*n)-1)

theorem slice_eq (data start bits n : ℕ) :
    slice data start bits n = pack (2^bits) n (fun i => digit data bits (start+i)) := by
  simp only [slice, digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp only [pow_mul]
  induction n generalizing start with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pow_succ' (2^bits) n, Nat.mod_mul, pack, Nat.add_zero, Nat.div_div_eq_div_mul,
      ← pow_succ, ih (start+1)]
    apply congrArg (fun z => data / (2^bits)^start % 2^bits + 2^bits * z)
    apply pack_congr
    intro i _
    rw [Nat.add_assoc, Nat.add_comm 1 i]

def ones (bits n : ℕ) := (2^(bits*n)-1)/(2^bits-1)

theorem ones_eq (hw : 0 < w) (n : ℕ) :
    ones w n = pack (2^w) n (fun _ => 1) := by
  have hB : 1 < (2:ℕ)^w := Nat.one_lt_pow hw.ne' (by decide)
  have e : (2^w)^n = (2^w-1) * pack (2^w) n (fun _ => 1) + 1 := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pow_succ, ih, pack]
      generalize pack (2^w) n (fun _ => 1) = x
      generalize (2:ℕ)^w = B at *
      have h : B = B - 1 + 1 := by omega
      conv_lhs => rhs; rw [h]
      conv_rhs => lhs; rhs; rhs; lhs; rw [h]
      ring
  unfold ones
  rw [pow_mul, e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

theorem repeat_eq (hw : 0 < w) (n c : ℕ) :
    c * ones w n = pack (2^w) n (fun _ => c) := by
  rw [ones_eq hw, pack_mul]
  simp

/-- A successful comparison certifies a lower bound throughout a slice. -/
theorem lower_bound {data start c : ℕ} (hc : c < 2^w)
    (hd : ∀ i < n, digit data (w+1) (start+i) < 2^w)
    (h : cmp (c * ones (w+1) n) (slice data start (w+1) n)
      (ones (w+1) n <<< w) = true) :
    ∀ i < n, c ≤ digit data (w+1) (start+i) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm _ (2^w),
    repeat_eq (Nat.succ_pos w), repeat_eq (Nat.succ_pos w), slice_eq] at h
  exact cmp_sound (fun _ _ => hc) hd h

/-- The low field is 1, followed by 2, ..., n. -/
def rising (w n : ℕ) := (n * 2^(w*n) - ones w n) / (2^w-1)

def falling (w n : ℕ) := (n+1) * ones w n - rising w n

theorem rising_eq (hw : 0 < w) (n : ℕ) :
    rising w n = pack (2^w) n (fun i => i+1) := by
  let B : ℕ := 2^w
  have hB : 1 < B := Nat.one_lt_pow hw.ne' (by decide)
  let O := fun n => pack B n (fun _ => 1)
  let P := fun n => pack B n (fun i => i+1)
  have ident : B * P n + O n = n * B^n + P n := by
    induction n with
    | zero => simp [P, O, pack]
    | succ n ih =>
      have eo : O (n+1) = 1 + B * O n := rfl
      have ep : P (n+1) = 1 + B * (P n + O n) := by
        unfold P O
        rw [pack_add, pack]
      have eg : B * O n + 1 = B^n + O n := by
        clear ih eo ep
        induction n with
        | zero => simp [O, pack]
        | succ k hk =>
          have h : O (k+1) = 1 + B * O k := rfl
          rw [h, pow_succ]
          calc
            _ = B * (B * O k + 1) + 1 := by ring
            _ = _ := by rw [hk]; ring
      rw [eo, ep, pow_succ]
      calc
        _ = B * (B * P n + O n) + B * (B * O n + 1) + 1 := by ring
        _ = _ := by rw [ih, eg]; ring
  have he : n * B^n - O n = (B-1) * P n := by
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  unfold rising
  rw [ones_eq hw, pow_mul]
  change (n * B^n - O n) / (B-1) = P n
  rw [he, Nat.mul_div_cancel_left _ (by omega)]

theorem falling_eq (hw : 0 < w) (n : ℕ) :
    falling w n = pack (2^w) n (fun i => n - i) := by
  unfold falling
  rw [repeat_eq hw, rising_eq hw]
  have h : pack (2^w) n (fun _ => n+1) =
      pack (2^w) n (fun i => n-i) + pack (2^w) n (fun i => i+1) := by
    rw [pack_add]
    apply pack_congr
    intro i hi
    omega
  rw [h, Nat.add_sub_cancel]

/-- Compare all m interior ordinates with a chord across m+1 intervals.
The R and J checks use upper = true. The L check uses upper = false.
The error c has already been scaled by the number of intervals. -/
def knot (upper : Bool) (data start m a b c : ℕ) : Bool :=
  let x := rising 72 m
  let y := falling 72 m
  let g := ones 72 m <<< 71
  let z := (m+1) * slice data start 72 m
  let e := c * ones 72 m
  if upper then cmp z (e + a*y + b*x) g else cmp (a*y + b*x) (e + z) g

theorem knot_sound {upper : Bool} {data start m a b c : ℕ}
    (hm : m < 256) (ha : a ≤ 2^52) (hb : b ≤ 2^52) (hc : c ≤ 2^64)
    (hd : ∀ i < m, digit data 72 (start+i) ≤ 2^52)
    (h : knot upper data start m a b c = true) :
    ∀ i < m, let z := (m+1) * digit data 72 (start+i)
             if upper then z ≤ c + a*(m-i) + b*(i+1)
             else a*(m-i) + b*(i+1) ≤ c + z := by
  have hw : 0 < (72:ℕ) := by decide
  have hz (i) (hi : i < m) :
      (m+1) * digit data 72 (start+i) ≤ 256 * 2^52 :=
    Nat.mul_le_mul hm (hd i hi)
  have hl (i) (_ : i < m) : a*(m-i) ≤ 2^52 * 256 :=
    Nat.mul_le_mul ha (by omega)
  have hr (i) (hi : i < m) : b*(i+1) ≤ 2^52 * 256 :=
    Nat.mul_le_mul hb (by omega)
  unfold knot at h
  simp only [Nat.shiftLeft_eq, Nat.mul_comm (ones 72 m) (2^71),
    repeat_eq hw, rising_eq hw, falling_eq hw, slice_eq, pack_mul, pack_add] at h
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
  all_goals
    refine cmp_sound (w := 71) ?_ ?_ h
    all_goals
      intro i hi
      have := hz i hi
      have := hl i hi
      have := hr i hi
      omega

end Sharp.PackedOrder
