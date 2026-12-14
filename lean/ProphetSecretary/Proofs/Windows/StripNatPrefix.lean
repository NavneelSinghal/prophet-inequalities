module

public import ProphetSecretary.Proofs.Windows.StripNatGrid

/-! Block boundaries cannot bisect a quadratic interval. Establish the
common prefix once from the edges, including at a changing cap. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl.Band
open Set Integer
variable {b p : Band} {k m : ℕ}

theorem Grid.limit (g : Grid b k) : k ≤ b.n := by
  cases g with
  | start => omega
  | step _ h _ _ => exact h
  | strip _ h => exact h.stop

theorem Grid.not_mid (g : Grid b k) (hm : b.right (k+1) = 1) : ¬Grid b (k+1) := by
  induction g with
  | start =>
    intro h
    cases h with
    | step _ _ _ hf => omega
  | @step i _ _ _ hf _ =>
    intro h
    cases h with
    | step _ _ _ h' => omega
    | strip _ t => have := t.first; omega
  | @strip i _ t ih =>
    intro h
    cases h with
    | step _ _ _ h' => omega
    | strip gg _ => exact ih t.first gg

theorem pos_mono (v : b.Valid) (h : m ≤ k) (hk : k ≤ b.n) : b.pos m ≤ b.pos k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans (ih (by omega)) (pos_lt v hk).le

theorem Grid.prefix (gm : Grid b m) (gk : Grid b k) (v : b.Valid)
    (h : m ≤ k) {w : ℝ} (hw : w ≤ b.pos m) :
    b.read w k = b.read w m := by
  induction gk with
  | start => have : m=0 := by omega
             subst m; rfl
  | @step j prev _ _ hf ih =>
    by_cases hj : m = j+1
    · subst m; rfl
    have hm : m ≤ j := by omega
    rw [read,ite_eq_left hf,ite_eq_left (hw.trans (pos_mono v hm prev.limit))]
    exact ih hm
  | @strip j prev t ih =>
    by_cases hj : m = j+2
    · subst m; rfl
    have ne : m ≠ j+1 := by rintro rfl; exact prev.not_mid t.first gm
    have hm : m ≤ j := by omega
    rw [read,ite_eq_right (by rw [t.second]; decide), Nat.add_sub_cancel,
      ite_eq_left (hw.trans (pos_mono v hm prev.limit))]
    exact ih hm

theorem same (hl : b.Linked (some p)) (hj : k ≤ p.n) :
    b.knot k = p.knot k ∧ (k ≠ 0 → b.right k = p.right k) ∧
    (b.column k).tail = (p.column k).top ∧ (b.column k).g = (p.column k).f := by
  have hh := hl.2.2.2 k (hj.trans hl.2.2.1)
  rwa [Matches,ite_eq_left hj] at hh

theorem same_pos (hl : b.Linked (some p)) (hj : k ≤ p.n) :
    b.pos k = p.pos k := by rw [pos,pos,(same hl hj).1]

theorem Grid.transfer (hl : b.Linked (some p)) (g : Grid p k) : Grid b k := by
  induction g with
  | start => exact .start
  | @step j _ hs dx hf ih =>
    have h := same hl hs
    exact .step ih (hs.trans hl.2.2.1) (by rw [h.1,dx,(same hl (by omega : j ≤ p.n)).1])
      (by rw [h.2.1 (by omega),hf])
  | @strip j _ t ih =>
    have hs := t.stop
    have h := same hl hs
    have h' := same hl (show j+1 ≤ p.n by omega)
    exact .strip ih ⟨t.start, hs.trans hl.2.2.1,
      by rw [h'.1,h.1,(same hl (show j ≤ p.n by omega)).1,t.mid],
      by rw [h'.2.1 (by omega),t.first],by rw [h.2.1 (by omega),t.second]⟩

theorem column_zero (b : Band) :
    b.column 0 = ⟨0,0,0,0,0⟩ := by
  simp [column,entry,origin_read,Col.read,price,factor]

theorem pos_zero (b : Band) : b.pos 0 = 0 := by simp [pos,knot,Integer.prob]

/-- Boolean form of the same coverage certificate. Start from the cap
and use the right flag to choose between a single edge and a whole pair. -/
def gridPair (b : Band) : ℕ → Bool × Bool
  | 0 => (true,true)
  | k+1 =>
      let prev := gridPair b k
      let ok := if b.right (k+1) = 0 then
          Nat.beq (b.knot (k+1)) (b.knot k+2) && prev.1
        else Nat.ble 2 k && Nat.beq (b.right (k+1)) 1 && Nat.beq (b.right k) 1 &&
          Nat.beq (b.knot k*2) (b.knot (k-1)+b.knot (k+1)) && prev.2
      (ok,prev.1)

def gridOK (b : Band) (k : ℕ) := (gridPair b k).1

theorem grid_of_ok (hk : k ≤ b.n) (h : b.gridOK k = true) : Grid b k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact .start
    | succ k =>
      rw [gridOK,gridPair] at h
      dsimp only at h
      split at h
      next flag =>
        simp only [Bool.and_eq_true,Nat.beq_eq] at h
        exact .step (ih k (by omega) (by omega) h.2) hk h.1 flag
      next =>
        simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
        obtain ⟨⟨⟨⟨hk',f⟩,g⟩,m⟩,prev⟩ := h
        cases k with
        | zero => omega
        | succ k =>
          exact .strip (ih k (by omega) (by omega) prev) ⟨by omega,hk,m,g,f⟩

end Sharp.Windows.StripDP.NatControl.Band
