module

public import ProphetSecretary.Proofs.IID.MiddleSeries

@[expose] public section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle.Series
variable {I : Set ℝ} {a b : Series} {n : ℕ} {x : ℝ} {f g : ℝ → ℝ}

theorem const_holds {q : Q} {y : ℝ} (h : q.Holds y) :
    Holds (const q) I x n (fun _ => y) := by
  intro i _
  cases i with
  | zero => simpa [const] using h
  | succ i => simpa [const,coeff,iteratedDerivWithin_const] using zero_holds

theorem time_holds {q : Q} (h : q.Holds x) (hI : UniqueDiffOn ℝ I) (hx : x ∈ I) :
    Holds (time q) I x n (fun t => t) := by
  intro i _
  cases i with
  | zero => simpa [time] using h
  | succ i =>
    have hd (t : ℝ) (_ : t ∈ I) : HasDerivWithinAt (fun z => z) ((fun _ => (1:ℝ)) t) I t :=
      (hasDerivAt_id' t).hasDerivWithinAt
    rw [coeff_step hI hd hx]
    cases i with
    | zero => simpa [time] using Q.nat_holds 1
    | succ i => simpa [time,coeff,iteratedDerivWithin_const] using zero_holds

theorem Holds.val (ha : Holds a I x n f) : (a 0).Holds (f x) := by
  simpa only [coeff_zero] using ha 0 (Nat.zero_le _)

theorem Holds.add (ha : Holds a I x n f) (hb : Holds b I x n g)
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I)
    (hx : x ∈ I) : Holds (add a b) I x n (fun t => f t + g t) := by
  intro i hi
  rw [coeff,iteratedDerivWithin_fun_add hx hI ((hf x hx).of_le (by simp))
    ((hg x hx).of_le (by simp)),add_div]
  exact (ha i hi).add (hb i hi)

theorem Holds.neg (ha : Holds a I x n f) :
    Holds (neg a) I x n (fun t => -f t) := by
  intro i hi
  rw [coeff,iteratedDerivWithin_fun_neg,neg_div]
  exact (ha i hi).neg

theorem Holds.mul (ha : Holds a I x n f) (hb : Holds b I x n g)
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I)
    (hx : x ∈ I) : Holds (mul a b) I x n (fun t => f t * g t) := by
  intro i hi
  rw [coeff_mul hI hf hg hx]
  exact sum_holds fun j hj => (ha j (by omega)).mul (hb (i-j) (by omega))

theorem Holds.div (ha : Holds a I x n f) (hb : Holds b I x n g)
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I)
    (hn : ∀ t ∈ I, g t ≠ 0) (hx : x ∈ I) (hd : (b 0).positive = true) :
    Holds (div n a b) I x n (fun t => f t / g t) := by
  unfold Holds Series.div
  apply fill_holds
  · rw [coeff_zero]
    exact ha.val.div hb.val hd
  intro k hk s hs
  rw [coeff_div hI hf hg hn hx]
  exact ((ha _ hk).sub (sum_holds fun i hi =>
    (hs _ (by omega)).mul (hb _ (by omega)))).div hb.val hd

theorem Holds.ex (ha : Holds a I x n f) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I) (hx : x ∈ I) (he : (a 0).expOK = true) :
    Holds (ex n a) I x n (fun t => exp (f t)) := by
  unfold Holds Series.ex
  apply fill_holds
  · rw [coeff_zero]
    exact ha.val.ex he
  intro k hk s hs
  rw [coeff_exp hI hf hx]
  exact (sum_holds fun i hi =>
    ((Q.nat_holds _).mul (ha _ (by omega))).mul (hs _ (by omega))).byNat _ (by omega)

end Sharp.IID.Middle.Series
