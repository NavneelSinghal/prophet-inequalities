module

public import ProphetSecretary.Proofs.Prices.Arithmetic

/-! A passing box is excluded directly or by splitting its longest side
and checking both closed halves. -/

@[expose] public section
namespace Sharp.PS.Mass
open Sharp.Prices.Cert Set

def cover (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, x, y, r, s, a, b =>
    test x y r s a b ||
      (if max (s-r) (b-a) ≤ y-x then
        let m := (x+y)/2
        cover test n x m r s a b && cover test n m y r s a b
      else if b-a ≤ s-r then
        let m := (r+s)/2
        cover test n x y r m a b && cover test n x y m s a b
      else
        let m := (a+b)/2
        cover test n x y r s a m && cover test n x y r s m b)

theorem cover_sound {test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {q t u : ℝ}
    (h : ∀ x y r s a b : ℕ, q ∈ Icc (val x) (val y) → t ∈ Icc (val r) (val s) →
      u ∈ Icc (val a) (val b) → test x y r s a b = true → False)
    {n x y r s a b : ℕ} (hq : q ∈ Icc (val x) (val y))
    (ht : t ∈ Icc (val r) (val s)) (hu : u ∈ Icc (val a) (val b))
    (pass : cover test n x y r s a b = true) : False := by
  induction n generalizing x y r s a b with
  | zero => simp [cover] at pass
  | succ n ih =>
    rw [cover,Bool.or_eq_true] at pass
    rcases pass with hp|hp
    · exact h x y r s a b hq ht hu hp
    split_ifs at hp <;> simp only [Bool.and_eq_true] at hp
    · rcases le_total q (val ((x+y)/2)) with hl|hr
      · exact ih ⟨hq.1,hl⟩ ht hu hp.1
      · exact ih ⟨hr,hq.2⟩ ht hu hp.2
    · rcases le_total t (val ((r+s)/2)) with hl|hr
      · exact ih hq ⟨ht.1,hl⟩ hu hp.1
      · exact ih hq ⟨hr,ht.2⟩ hu hp.2
    · rcases le_total u (val ((a+b)/2)) with hl|hr
      · exact ih hq ht ⟨hu.1,hl⟩ hp.1
      · exact ih hq ht ⟨hr,hu.2⟩ hp.2

end Sharp.PS.Mass
