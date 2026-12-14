module

public import ProphetSecretary.Proofs.IID.MiddleExpr
public import ProphetSecretary.Proofs.IID.MiddleSeriesSound

/-! Interpretation of scalar expressions on boxes and on Taylor series. -/
@[expose] public section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle.Expr
variable {n : ℕ}

theorem range_sound {T : Q} {X : Fin n → Q} {t : ℝ} {x : Fin n → ℝ}
    (ht : T.Holds t) (hx : ∀ i, (X i).Holds (x i)) (e : Expr n) (h : ok T X e = true) :
    regular t x e ∧ (range T X e).Holds (eval t x e) := by
  induction e with
  | num c => exact ⟨trivial,Q.exact_holds _⟩
  | time => exact ⟨trivial,ht⟩
  | state i => exact ⟨trivial,hx i⟩
  | add a b ia ib =>
    rw [ok,Bool.and_eq_true] at h
    exact ⟨⟨(ia h.1).1,(ib h.2).1⟩,(ia h.1).2.add (ib h.2).2⟩
  | neg a ia => exact ⟨(ia h).1,(ia h).2.neg⟩
  | mul a b ia ib =>
    rw [ok,Bool.and_eq_true] at h
    exact ⟨⟨(ia h.1).1,(ib h.2).1⟩,(ia h.1).2.mul (ib h.2).2⟩
  | div a b ia ib =>
    simp only [ok,Bool.and_eq_true] at h
    obtain ⟨hu,ha⟩ := ia h.1.1
    obtain ⟨hv,hb⟩ := ib h.1.2
    exact ⟨⟨hu,hv,hb.pos h.2⟩,ha.div hb h.2⟩
  | ex a ia =>
    rw [ok,Bool.and_eq_true] at h
    exact ⟨(ia h.1).1,(ia h.1).2.ex h.2⟩

private theorem fill_zero (q : Q) (f : ℕ → Series → Q) (k : ℕ) :
    Series.fill q f k 0 = q := by
  induction k with
  | zero => simp [Series.fill,Series.const]
  | succ k ih => simpa [Series.fill] using ih

theorem jet_zero (k : ℕ) (T : Q) (X : Fin n → Series) (e : Expr n) :
    jet k T X e 0 = range T (fun i => X i 0) e := by
  induction e <;> simp [jet,range,Series.const,Series.time,Series.add,Series.mul,
    Series.neg,Series.div,Series.ex,fill_zero,Series.sum,Series.zero,Q.exact,Q.add] at *
  all_goals simp_all [Q.mul]

theorem jet_sound {I : Set ℝ} {T : Q} {X : Fin n → Series} {t : ℝ}
    {x : ℝ → Fin n → ℝ} {k : ℕ} (hI : UniqueDiffOn ℝ I) (hti : t ∈ I)
    (ht : T.Holds t) (hx : ∀ i, Series.Holds (X i) I t k (fun y => x y i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun y => x y i) I)
    (e : Expr n) (h : ok T (fun i => X i 0) e = true)
    (hr : ∀ y ∈ I, regular y (x y) e) :
    ContDiffOn ℝ ∞ (fun y => eval y (x y) e) I ∧
    Series.Holds (jet k T X e) I t k (fun y => eval y (x y) e) := by
  induction e with
  | num c => exact ⟨contDiffOn_const,Series.const_holds (Q.exact_holds c)⟩
  | time => exact ⟨contDiffOn_id,Series.time_holds ht hI hti⟩
  | state i => exact ⟨hf i,hx i⟩
  | add a b ia ib =>
    rw [ok,Bool.and_eq_true] at h
    obtain ⟨ha,ja⟩ := ia h.1 fun y hy => (hr y hy).1
    obtain ⟨hb,jb⟩ := ib h.2 fun y hy => (hr y hy).2
    exact ⟨ha.add hb,ja.add jb hI ha hb hti⟩
  | neg a ia =>
    obtain ⟨ha,ja⟩ := ia h hr
    exact ⟨ha.neg,ja.neg⟩
  | mul a b ia ib =>
    rw [ok,Bool.and_eq_true] at h
    obtain ⟨ha,ja⟩ := ia h.1 fun y hy => (hr y hy).1
    obtain ⟨hb,jb⟩ := ib h.2 fun y hy => (hr y hy).2
    exact ⟨ha.mul hb,ja.mul jb hI ha hb hti⟩
  | div a b ia ib =>
    simp only [ok,Bool.and_eq_true] at h
    obtain ⟨ha,ja⟩ := ia h.1.1 fun y hy => (hr y hy).1
    obtain ⟨hb,jb⟩ := ib h.1.2 fun y hy => (hr y hy).2.1
    have hn (y) (hy : y ∈ I) : eval y (x y) b ≠ 0 := (hr y hy).2.2.ne'
    exact ⟨ha.div hb hn,ja.div jb hI ha hb hn hti (by rw [jet_zero]; exact h.2)⟩
  | ex a ia =>
    rw [ok,Bool.and_eq_true] at h
    obtain ⟨ha,ja⟩ := ia h.1 hr
    exact ⟨ha.exp,ja.ex hI ha hti (by rw [jet_zero]; exact h.2)⟩

end Sharp.IID.Middle.Expr
