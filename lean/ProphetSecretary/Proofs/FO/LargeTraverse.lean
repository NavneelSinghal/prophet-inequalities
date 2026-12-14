module

public import ProphetSecretary.Proofs.FO.LargeDP

@[expose] public section
namespace Sharp.FO.Large

private theorem line_sound {B c : ℕ} {l a x : Node} {xs : List Node}
    (h : checkLine B c l a x xs = true) {j : ℕ} (hj : j < xs.length) :
    checkPair B c l a ((x :: xs)[j]'(by simp; omega)) xs[j] = true := by
  induction j generalizing x xs with
  | zero =>
    cases xs with
    | nil => simp at hj
    | cons y ys => exact (Bool.and_eq_true_iff.mp h).1
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      rw [List.getElem_cons_succ,List.getElem_cons_succ]
      exact ih (Bool.and_eq_true_iff.mp h).2 (Nat.lt_of_succ_lt_succ hj)

private theorem pairs_sound {B c : ℕ} {xs : List Node}
    (hdp : checkDP B c xs = true) {i j : ℕ} (hj : j < xs.length) (hij : i < j) :
    basic B c (xs[i]'(by omega)) xs[j] = true ∧
      (i+1 < j → checkPair B c (xs[i]'(by omega)) (xs[i+1]'(by omega))
        (xs[j-1]'(by omega)) xs[j] = true) := by
  induction i generalizing xs j with
  | zero =>
    match xs with
    | [] => simp at hj
    | [_] => simp at hj; omega
    | l :: a :: rest =>
      rw [checkDP,Bool.and_eq_true,Bool.and_eq_true] at hdp
      match j with
      | 0 => omega
      | 1 => exact ⟨hdp.1.1,fun h => by omega⟩
      | j+2 =>
        have h := line_sound hdp.1.2 (j := j) (by simp at hj; omega)
        exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1,fun _ => h⟩
  | succ i ih =>
    match xs, j with
    | [], _ => simp at hj
    | [_], _ => simp at hj; omega
    | _, 0 => omega
    | l :: a :: rest, j+1 =>
      have t := ih (xs := a :: rest) (j := j) (Bool.and_eq_true_iff.mp hdp).2
        (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
      refine ⟨t.1,fun h => ?_⟩
      have jpos : 0 < j := by omega
      cases j with
      | zero => omega
      | succ j => exact t.2 (by omega)

theorem checkDP_sound {B c : ℕ} {xs : List Node} (hdp : checkDP B c xs = true)
    {m : ℕ} (hm : xs.length = m+1) {N : ℕ → Node}
    (hN : ∀ i (hi : i ≤ m), N i = xs[i]'(by omega)) {i j : ℕ}
    (hj : j ≤ m) (hij : i < j) : basic B c (N i) (N j) = true ∧
    (i+1 < j → checkPair B c (N i) (N (i+1)) (N (j-1)) (N j) = true) := by
  rw [hN i (by omega),hN j hj,hN (i+1) (by omega),hN (j-1) (by omega)]
  exact pairs_sound hdp (by omega) hij

end Sharp.FO.Large
