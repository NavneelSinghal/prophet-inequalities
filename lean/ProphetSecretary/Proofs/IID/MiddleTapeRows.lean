module

public import ProphetSecretary.Proofs.IID.MiddleTapeStep

/-! Each row is an untrusted series of interval coefficients. Checking
one operation at all orders lets every use of its result share the same
proof. The order used to evaluate a quotient or exponential may exceed
the order requested by the ODE recurrence. -/
@[expose] public section
namespace Sharp.IID.Middle.Model.Rows
open Series

def equalQ (x y : Q) : Bool := decide (x.lo = y.lo) && decide (x.hi = y.hi)
def equalRow (n : ℕ) (x y : Series) : Bool :=
  (List.range n).all fun j => equalQ (x j) (y j)
def updateRow (x f : Series) (n : ℕ) : Bool :=
  (List.range n).all fun j => equalQ (x (j+1)) ((f j).byNat (j+1))

theorem eqQ {x y : Q} (h : equalQ x y = true) : x = y := by
  cases x; cases y; simpa [equalQ] using h

variable {d k j n : ℕ} {a b c r : Series}

theorem entry (h : equalRow d a b = true) (hj : j < d) : b j = a j :=
  (eqQ (List.all_eq_true.mp h j (List.mem_range.mpr hj))).symm

private theorem sum_eq {f g : Series} (h : ∀ i < k, f i = g i) :
    Series.sum f k = Series.sum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Series.sum, Series.sum, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem restrict_fill {v : Q} {step : ℕ → Series → Q}
    (hk : k ≤ d) (hj : j ≤ k) : fill v step k j = fill v step d j := by
  induction d, hk using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [fill]
    simpa only [ite_eq_right (show j ≠ i+1 by omega)] using ih

private theorem fill_eq {v w : Q} {f g : ℕ → Series → Q}
    (v0 : v = w)
    (hs : ∀ i < k, ∀ x y : Series, (∀ l ≤ i, x l = y l) → f i x = g i y)
    (hj : j ≤ k) : fill v f k j = fill w g k j := by
  induction k generalizing j with
  | zero => subst w; rfl
  | succ k ih =>
    have h := fun l (hl : l ≤ k) => ih (fun i hi => hs i (by omega)) hl
    rw [fill,fill]
    dsimp only
    split
    · exact hs k (by omega) _ _ h
    · exact h j (by omega)

private theorem div_eq {x y : Series} (hk : k ≤ d)
    (hx : ∀ i ≤ k, x i = a i) (hy : ∀ i ≤ k, y i = b i) (hj : j ≤ k) :
    Series.div k x y j = Series.div d a b j := by
  unfold Series.div
  rw [← restrict_fill hk hj]
  refine fill_eq (by rw [hx 0 (by omega), hy 0 (by omega)]) ?_ hj
  intro i hi u v huv
  rw [hx (i+1) hi,hy 0 (by omega)]
  congr 2
  apply sum_eq
  intro l hl
  rw [huv l (by omega),hy _ (by omega)]

private theorem ex_eq {x : Series} (hk : k ≤ d) (hx : ∀ i ≤ k, x i = a i)
    (hj : j ≤ k) : Series.ex k x j = Series.ex d a j := by
  unfold Series.ex
  rw [← restrict_fill hk hj]
  refine fill_eq (by rw [hx 0 (by omega)]) ?_ hj
  intro i hi u v huv
  congr 1
  apply sum_eq
  intro l hl
  rw [hx _ (by omega),huv _ (by omega)]

def Row (d : ℕ) (T : Q) (X : Fin n → Series) (e : Expr n) (r : Series) : Prop :=
  ∀ k < d, ∀ Y : Fin n → Series, (∀ i j, j ≤ k → Y i j = X i j) →
    ∀ j ≤ k, Expr.jet k T Y e j = r j

variable {T : Q} {X : Fin n → Series} {e f : Expr n}

theorem num {v : ℤ} : Row d T X (.num v) (Series.const (Q.exact v)) :=
  fun _ _ _ _ _ _ => rfl

theorem time : Row d T X .time (Series.time T) :=
  fun _ _ _ _ _ _ => rfl

theorem state {i : Fin n} : Row d T X (.state i) (X i) :=
  fun _ _ _ h _ hj => h i _ hj

theorem neg (he : Row d T X e a) (hc : equalRow d r (Series.neg a) = true) :
    Row d T X (.neg e) r := by
  intro k hk Y hy l hl
  rw [← entry hc (show l < d by omega),Expr.jet,Series.neg,Series.neg,he k hk Y hy l hl]

theorem add (he : Row d T X e a) (hf : Row d T X f b)
    (hc : equalRow d r (Series.add a b) = true) : Row d T X (.add e f) r := by
  intro k hk Y hy l hl
  rw [← entry hc (show l < d by omega),Expr.jet,Series.add,Series.add,
    he k hk Y hy l hl,hf k hk Y hy l hl]

theorem mul (he : Row d T X e a) (hf : Row d T X f b)
    (hc : equalRow d r (Series.mul a b) = true) : Row d T X (.mul e f) r := by
  intro k hk Y hy l hl
  rw [← entry hc (show l < d by omega),Expr.jet]
  apply sum_eq
  intro i hi
  rw [he k hk Y hy i (by omega),hf k hk Y hy (l-i) (by omega)]

theorem div (he : Row d T X e a) (hf : Row d T X f b)
    (hc : equalRow d r (Series.div (d-1) a b) = true) : Row d T X (.div e f) r := by
  intro k hk Y hy l hl
  rw [← entry hc (show l < d by omega),Expr.jet]
  exact div_eq (by omega) (he k hk Y hy) (hf k hk Y hy) hl

theorem ex (he : Row d T X e a)
    (hc : equalRow d r (Series.ex (d-1) a) = true) : Row d T X (.ex e) r := by
  intro k hk Y hy l hl
  rw [← entry hc (show l < d by omega),Expr.jet]
  exact ex_eq (by omega) (he k hk Y hy) hl

abbrev zeros : Series := Series.const (Q.exact 0)

private theorem zeros_at (i : ℕ) : zeros i = Series.zero := by
  simp [zeros, Series.const, Series.zero]

private theorem sum_zero {g : Series} (h : ∀ i < k, g i = Series.zero) :
    Series.sum g k = Series.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Series.sum,ih (fun i hi => h i (by omega)),h k (by omega)]
    rfl

theorem neg_zero (he : Row d T X e zeros) : Row d T X (.neg e) zeros := by
  intro k hk Y hy i hi
  rw [Expr.jet,Series.neg,he k hk Y hy i hi,zeros_at]
  rfl

theorem add_zero (he : Row d T X e a) (hf : Row d T X f zeros) :
    Row d T X (.add e f) a := by
  intro k hk Y hy i hi
  rw [Expr.jet,Series.add,he k hk Y hy i hi,hf k hk Y hy i hi,zeros_at]
  simp [Q.add,Series.zero,Q.exact]

theorem zero_add (he : Row d T X e zeros) (hf : Row d T X f b) :
    Row d T X (.add e f) b := by
  intro k hk Y hy i hi
  rw [Expr.jet,Series.add,he k hk Y hy i hi,hf k hk Y hy i hi,zeros_at]
  simp [Q.add,Series.zero,Q.exact]

theorem mul_zero (he : Row d T X e a) (hf : Row d T X f zeros) :
    Row d T X (.mul e f) zeros := by
  intro k hk Y hy i hi
  rw [Expr.jet,zeros_at]
  apply sum_zero
  intro l hl
  rw [he k hk Y hy l (by omega), hf k hk Y hy (i-l) (by omega),zeros_at]
  simp [Q.mul,Series.zero,Q.exact,Q.ceil]

theorem zero_mul (he : Row d T X e zeros) (hf : Row d T X f b) :
    Row d T X (.mul e f) zeros := by
  intro k hk Y hy i hi
  rw [Expr.jet,zeros_at]
  apply sum_zero
  intro l hl
  rw [he k hk Y hy l (by omega), hf k hk Y hy (i-l) (by omega),zeros_at]
  simp [Q.mul,Series.zero,Q.exact,Q.ceil]

def Updated (d : ℕ) (T : Q) (X : Fin n → Series) (B : Box n) (F : Field n) (i : Fin n) :=
  X i 0 = B i ∧ ∃ r, Row d T X (F i) r ∧ updateRow (X i) r d = true

variable {B : Box n} {F : Field n}
theorem updated {i : Fin n} (hr : Row d T X (F i) r)
    (hz : equalQ (X i 0) (B i) = true) (hu : updateRow (X i) r d = true) :
    Updated d T X B F i := ⟨eqQ hz, r, hr, hu⟩

theorem compute_eq (h : ∀ i, Updated d T X B F i) :
    ∀ i j, j ≤ d → compute F T B d i j = X i j := by
  suffices ∀ k ≤ d, ∀ i j, j ≤ k → compute F T B k i j = X i j from this d le_rfl
  intro k
  induction k with
  | zero =>
    intro _ i j hj
    rw [show j = 0 by omega, compute_zero]
    exact (h i).1.symm
  | succ k ih =>
    intro hk i j hj
    rw [compute]
    dsimp only
    split
    · subst j
      obtain ⟨_,r,hr,hu⟩ := h i
      rw [hr k hk _ (ih (by omega)) k le_rfl]
      exact (eqQ (List.all_eq_true.mp hu k (List.mem_range.mpr hk))).symm
    · exact ih (by omega) i j (by omega)

private theorem horner_eq (dt : Q) (h : ∀ i < k, a i = b i) (q : Q) :
    horner a dt k q = horner b dt k q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [horner,horner,h k (by omega)]
    exact ih (fun i hi => h i (by omega)) _

def replay (s : Step n) (p : Point n) (F : Field n) (C W : Fin n → Series) : Bool :=
  decide (p.t < s.next.t) && (List.finRange n).all fun i =>
    Expr.ok (s.T p) s.whole (F i) && Expr.ok (Q.exact p.t) p.box (F i) &&
    (p.box i).subset (s.whole i) &&
    ((p.box i).add ((s.dt p).mul (s.velocities p F i))).subset (s.whole i) &&
    (Series.endpoint s.order (C i) (W i) (s.dt p)).subset (s.next.box i)

theorem replay_sound {s : Step n} {p : Point n} {C W : Fin n → Series}
    (hc : ∀ i, Updated s.order (Q.exact p.t) C p.box F i)
    (hw : ∀ i, Updated (s.order+1) (s.T p) W s.whole F i)
    (h : replay s p F C W = true) : s.test p F = true := by
  have hend : s.finish p F = fun i => Series.endpoint s.order (C i) (W i) (s.dt p) := by
    funext i
    unfold Step.finish Series.endpoint
    rw [compute_eq hw i _ le_rfl]
    exact horner_eq _ (fun j hj => compute_eq hc i j (by omega)) _
  unfold Step.test
  rw [hend]
  exact h

end Sharp.IID.Middle.Model.Rows
