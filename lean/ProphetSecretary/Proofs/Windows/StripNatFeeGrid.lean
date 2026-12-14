module

public import ProphetSecretary.Proofs.Windows.StripNatCap

/-! Check fees locally within each block. A single edge ends at one grid
probability. A quadratic strip supplies all probabilities after its left
endpoint through its right endpoint. Its middle control is never read as
a separate endpoint, even when two quadratic strips are adjacent. -/

@[expose] public section
namespace Sharp.Windows.StripDP.NatControl
open Strip

/-- Visit just the endpoints used by readFee, going backwards from the cap. -/
def feeGridOK (test : ℕ → Bool) (b : Band) : ℕ → Bool
  | 0 => true
  | 1 => test 1
  | k+2 => test (k+2) &&
      if b.right (k+2) = 0 then feeGridOK test b (k+1) else feeGridOK test b k

/-- The first argument of test is the index of the first time cell of b. -/
def feeRunOK (test : ℕ → Band → ℕ → Bool) : ℕ → List Band → Bool
  | _, [] => true
  | e, b :: bs => feeGridOK (test (e-b.s) b) b b.n && feeRunOK test (e-b.s) bs

noncomputable section

def FeePoint (a : Test) (D : Bool) (b : Band) (base j : ℕ) (c : Fee) : Prop :=
  ∀ d < b.s,
    a.charge D (base+d) j ≤ line ((d:ℝ)/((b.s:ℝ)-1)) c.first c.last ∧
    c.credit ≤ b.s*(1-a.u j)*a.debit (base+d) j

def FeeKnot (a : Test) (D : Bool) (base : ℕ) (b : Band) (k : ℕ) : Prop :=
  if b.right k = 0 then FeePoint a D b base (b.knot k/2) (b.fee k)
  else ∀ j, b.knot (k-2)/2 < j → j ≤ b.knot k/2 →
    FeePoint a D b base j (b.chargeAt (k-2) (a.u j))

def FeeBlock (a : Test) (D : Bool) (base : ℕ) (b : Band) : Prop :=
  ∀ k, 0 < k → k ≤ b.n → b.Grid k → FeeKnot a D base b k

def FeeBlocks (a : Test) (D : Bool) : ℕ → List Band → Prop
  | _, [] => True
  | e, b :: bs => FeeBlock a D (e-b.s) b ∧ FeeBlocks a D (e-b.s) bs

variable {b : Band} {k m j base : ℕ} {a : Test} {D : Bool}

theorem Band.Grid.triple_of_right (g : b.Grid k) (hk : 0 < k) (hf : b.right k ≠ 0) :
    2 ≤ k ∧ b.Triple (k-2) := by
  cases g with
  | start => omega
  | step _ _ _ h => contradiction
  | strip _ ht => exact ⟨by omega,by simpa using ht⟩

/-- The valid prefixes of a grid are exactly the endpoints encountered
by the backward check. In particular a prefix cannot end at a midpoint. -/
theorem Band.Grid.fee_test {test : ℕ → Bool} (g : b.Grid k)
    (h : feeGridOK test b k = true) (gm : b.Grid m) (hm : 0 < m) (hle : m ≤ k) :
    test m = true := by
  induction g with
  | start => omega
  | @step p prev stop dx hf ih =>
    cases p with
    | zero =>
      have : m = 1 := by omega
      subst m
      exact h
    | succ p =>
      rw [feeGridOK,ite_eq_left hf,Bool.and_eq_true] at h
      rcases hle.eq_or_lt with rfl|hlt
      · exact h.1
      · exact ih h.2 (by omega)
  | @strip p prev ht ih =>
    have hf : b.right (p+2) ≠ 0 := by rw [ht.second]; decide
    rw [feeGridOK,ite_eq_right hf,Bool.and_eq_true] at h
    rcases hle.eq_or_lt with rfl|hlt
    · exact h.1
    · have hne : m ≠ p+1 := by rintro rfl; exact prev.not_mid ht.first gm
      exact ih h.2 (by omega)

theorem FeeBlock.read (h : FeeBlock a D base b) (hn : a.n = 1000)
    (g : b.Grid k) (hj : 0 < j) (hw : a.u j ≤ b.pos k) :
    FeePoint a D b base j (b.readFee (a.u j) k) := by
  induction g with
  | start =>
    have := (Band.compare_grid hn).mp hw
    simp [Band.knot] at this
    omega
  | @step p prev stop dx flag ih =>
    rw [Band.readFee,ite_eq_left flag]
    split
    next hx => exact ih hx
    next hx =>
      have hu := (Band.compare_grid hn).mp hw
      have hl := mt (Band.compare_grid hn).mpr hx
      have := prev.even
      have hk := h (p+1) (by omega) stop (.step prev stop dx flag)
      rw [FeeKnot,ite_eq_left flag,show b.knot (p+1)/2 = j by omega] at hk
      exact hk
  | @strip p prev ht ih =>
    have hf : b.right (p+2) ≠ 0 := by rw [ht.second]; decide
    rw [Band.readFee,ite_eq_right hf,Nat.add_sub_cancel]
    split
    next hx => exact ih hx
    next hx =>
      have hu := (Band.compare_grid hn).mp hw
      have hl := mt (Band.compare_grid hn).mpr hx
      have hk := h (p+2) (by omega) ht.stop (.strip prev ht)
      rw [FeeKnot,ite_eq_right hf,Nat.add_sub_cancel] at hk
      exact hk j (by omega) (by omega)

variable {bound : ℤ} {e i : ℕ} {bs : List Band} {later : Option Band}
  {p : Input} {r : Row} {test : ℕ → Band → ℕ → Bool}

theorem Run.feeBlocks_of_ok (hr : Run bound e later bs) (he : e ≤ 4000)
    (hg : ∀ b ∈ bs, b.gridOK b.n = true)
    (hok : feeRunOK test e bs = true)
    (hs : ∀ base b, b ∈ bs → base + b.s ≤ 4000 → b.Valid →
      ∀ k, 0 < k → k ≤ b.n → b.Grid k → test base b k = true → FeeKnot a D base b k) :
    FeeBlocks a D e bs := by
  induction hr with
  | initial => trivial
  | @step e later b bs hv _ hlen _ ih =>
    rw [feeRunOK,Bool.and_eq_true] at hok
    constructor
    · intro k hk hkn g
      have grid := Band.grid_of_ok le_rfl (hg b List.mem_cons_self)
      exact hs _ b List.mem_cons_self (by omega) hv k hk hkn g (grid.fee_test hok.1 g hk hkn)
    · exact ih (by omega) (fun u hu => hg u (List.mem_cons_of_mem _ hu)) hok.2
        (fun l u hu => hs l u (List.mem_cons_of_mem _ hu))

private theorem Run.feeHere (hr : Run bound e later bs) (hn : a.n = 1000)
    (hg : ∀ b ∈ bs, b.gridOK b.n = true) (h : FeeBlocks a D e bs)
    {u : Tick} (hu : lookup e i bs = some u) (hj : 0 < j)
    (hw : a.u j ≤ u.b.pos u.b.n) :
    let c := u.b.readFee (a.u j) u.b.n
    a.charge D i j ≤ line u.v c.first c.last ∧
    c.credit ≤ u.b.s*(1-a.u j)*a.debit i j := by
  induction hr with
  | initial => simp [lookup] at hu
  | @step e later b bs _ _ hlen _ ih =>
    rw [FeeBlocks] at h
    rw [lookup] at hu
    split at hu
    · exact ih (fun u hm => hg u (List.mem_cons_of_mem _ hm)) h.2 hu
    next hlo =>
      split at hu
      next hhi =>
        cases hu
        have g := Band.grid_of_ok le_rfl (hg b List.mem_cons_self)
        have hf := h.1.read hn g hj hw (i-(e-b.s)) (by omega)
        rw [Nat.add_sub_of_le (le_of_not_gt hlo)] at hf
        exact hf
      next => contradiction

theorem Run.fees (hr : Run bound 4000 none bs)
    (hg : ∀ b ∈ bs, b.gridOK b.n = true) (hc : caps r D 4000 bs = true)
    (h : FeeBlocks (p.full r) D 4000 bs) : Fees (p.full r) D bs := by
  intro i _ u hu j hj hp
  exact hr.feeHere rfl hg h hu hj (covers p hc hu hp)

theorem Run.fees_of_ok (hr : Run bound 4000 none bs)
    (hg : ∀ b ∈ bs, b.gridOK b.n = true) (hc : caps r D 4000 bs = true)
    (hok : feeRunOK test 4000 bs = true)
    (hs : ∀ base b, b ∈ bs → base + b.s ≤ 4000 → b.Valid →
      ∀ k, 0 < k → k ≤ b.n → b.Grid k → test base b k = true →
        FeeKnot (p.full r) D base b k) :
    Fees (p.full r) D bs :=
  hr.fees hg hc (hr.feeBlocks_of_ok le_rfl hg hok hs)

end
end Sharp.Windows.StripDP.NatControl
