module

public import ProphetSecretary.Proofs.FO.SmallCheckDefs

@[expose] public section

namespace Sharp.FO.Small

/-- Each chunk has 64 consecutive entries, including the low bits first.
Using the primitive natural number operations here saves kernel work. -/
def lookup (bits : ℕ) (chunks : ℕ → ℕ) (i : ℕ) :=
  Nat.land (Nat.shiftRight (chunks (Nat.shiftRight i 6)) (Nat.mul bits (Nat.land i 63)))
    (Nat.sub (Nat.shiftLeft 1 bits) 1)

/-- Check p on 2^k consecutive rows beginning at i. -/
def verify (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => p i
  | k+1, i => verify p k i && verify p k (i+2^k)

theorem verify_more {p : ℕ → Bool} {k i : ℕ}
    (l : verify p k i) (r : verify p k (i+2^k)) : verify p (k+1) i := by
  rw [verify, Bool.and_eq_true]
  exact ⟨l,r⟩

theorem verify_spec {p : ℕ → Bool} {k i : ℕ} (h : verify p k i) :
    ∀ j ∈ Set.Ico i (i+2^k), p j = true := by
  induction k generalizing i with
  | zero =>
    intro j hj
    rw [Set.mem_Ico,pow_zero] at hj
    rw [show j = i by omega]
    exact h
  | succ k ih =>
    rw [verify,Bool.and_eq_true] at h
    intro j hj
    rw [Set.mem_Ico,pow_succ] at hj
    by_cases hj' : j < i+2^k
    · exact ih h.1 _ ⟨hj.1,hj'⟩
    · exact ih h.2 _ ⟨by omega,by omega⟩

theorem verify_rows {p : ℕ → Bool} (h : verify p 12 0) : ∀ i < last, p i = true :=
  fun i hi => verify_spec h i ⟨Nat.zero_le i,hi⟩

theorem verify_nodes {p : ℕ → Bool} (h : verify p 12 0) (e : p last) :
    ∀ i ≤ last, p i = true := by
  intro i hi
  exact hi.eq_or_lt.elim (fun h => h.symm ▸ e) (verify_rows h i)

end Sharp.FO.Small
