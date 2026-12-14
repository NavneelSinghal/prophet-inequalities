module

public import ProphetSecretary.Proofs.Windows.StripNatSpatial
import Mathlib.Tactic.Linarith

/-! A probability grid is a sequence of single edges and quadratic
intervals. Each quadratic interval uses two edges in half-grid units.
Consequently a step of the actual grid never straddles a boundary. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl.Band
open Set Integer

inductive Grid (b : Band) : ℕ → Prop
  | start : Grid b 0
  | step {k : ℕ} (prev : Grid b k) (stop : k+1 ≤ b.n)
      (dx : b.knot (k+1) = b.knot k + 2) (flag : b.right (k+1) = 0) : Grid b (k+1)
  | strip {k : ℕ} (prev : Grid b k) (h : Triple b k) : Grid b (k+2)

variable {b : Band} {k : ℕ}

theorem Grid.even (h : Grid b k) : 2 ∣ b.knot k := by
  induction h with
  | start => simp [knot]
  | step _ _ dx _ ih => omega
  | strip _ ht ih => have := ht.mid; omega

def read (b : Band) (w : ℝ) : ℕ → Column
  | 0 => b.column 0
  | k+1 =>
      if b.right (k+1) = 0 then
        if w ≤ b.pos k then read b w k else b.column (k+1)
      else if w ≤ b.pos (k-1) then read b w (k-1) else b.atProb (k-1) w
termination_by n => n

theorem pos_lt (v : b.Valid) (hk : k+1 ≤ b.n) : b.pos k < b.pos (k+1) := by
  have hx : b.knot k < b.knot (k+1) := (v.order _ (by omega) hk).1
  simp only [pos,Integer.prob,Int.cast_natCast]
  exact div_lt_div_of_pos_right (by exact_mod_cast hx) (by norm_num)

theorem read_left (h : Grid b k) {w : ℝ} (hw : w ≤ b.pos 0) :
    b.read w k = b.column 0 := by
  have z (m : ℕ) : b.pos 0 ≤ b.pos m := by
    simp [pos,knot,Integer.prob]
    split <;> positivity
  induction h with
  | start => rw [read]
  | @step p _ _ _ hf ih =>
    rw [read,ite_eq_left hf,ite_eq_left (hw.trans (z p)),ih]
  | @strip p _ ht ih =>
    rw [read,ite_eq_right (show b.right (p+2) ≠ 0 by rw [ht.second]; decide)]
    simpa [hw.trans (z p)] using ih

theorem read_end (g : Grid b k) (v : b.Valid) :
    b.read (b.pos k) k = b.column k := by
  cases g with
  | start => rw [read]
  | step _ hk _ hf => rw [read,ite_eq_left hf,ite_eq_right (pos_lt v hk).not_ge]
  | @strip p _ ht =>
    have h := (ht.bounds v).1
    rw [read,ite_eq_right (show b.right (p+2) ≠ 0 by rw [ht.second]; decide)]
    simp [atProb,sample,h.ne',h.not_ge]

theorem Triple.read_eq (h : Triple b k) (g : Grid b k) (v : b.Valid)
    {w : ℝ} (hw : b.pos k ≤ w) :
    b.read w (k+2) = b.atProb k w := by
  rw [read,ite_eq_right (show b.right (k+2) ≠ 0 by rw [h.second]; decide)]
  rcases hw.eq_or_lt with rfl|hs
  · simp [read_end g v,atProb,sample]
  · simp [hs.not_ge]

variable {a : Test} {A F : Table} {i j : ℕ} {t : ℝ}

theorem compare_grid (hn : a.n = 1000) :
    a.u j ≤ b.pos k ↔ 2*j ≤ b.knot k := by
  simp only [Test.u,hn,pos,Integer.prob,Int.cast_natCast]
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_num
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem compare_pos (hn : a.n = 1000) :
    b.pos k ≤ a.u j ↔ b.knot k ≤ 2*j := by
  simp only [Test.u,hn,pos,Integer.prob,Int.cast_natCast]
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_num
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem along (g : Grid b k) (v : b.Valid) (hn : a.n = 1000)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : b.s = 1 → t = 1)
    (hb : a.earlier i = line t (weight b.h) (weight b.l))
    (hj : 2*(j+1) ≤ b.knot k)
    (hp : point a A F i j = (b.read (a.u j) k).eval (a.earlier i) t)
    (hq : point a A F i (j+1) = (b.read (a.u (j+1)) k).eval (a.earlier i) t) :
    Across a A F i j := by
  induction g with
  | start => simp [knot] at hj
  | @step p prev stop dx flag ih =>
    by_cases h : 2*(j+1) ≤ b.knot p
    · rw [read,ite_eq_left flag,ite_eq_left ((compare_grid hn).mpr (show 2*j ≤ b.knot p by omega))] at hp
      rw [read,ite_eq_left flag,ite_eq_left ((compare_grid hn).mpr h)] at hq
      exact ih h hp hq
    have := prev.even
    have x : a.u j = b.pos p := le_antisymm ((compare_grid hn).mpr (by omega))
      ((compare_pos hn).mpr (by omega))
    have y : a.u (j+1) = b.pos (p+1) := le_antisymm ((compare_grid hn).mpr hj)
      ((compare_pos hn).mpr (by omega))
    rw [x,read,ite_eq_left flag,ite_eq_left le_rfl,read_end prev v] at hp
    rw [y,read,ite_eq_left flag,ite_eq_right (pos_lt v stop).not_ge] at hq
    have hc := v.across (p+1) (by omega) stop t hs
    rw [flag] at hc
    exact .step ht hb (by rw [x,y]; exact hc) hp hq
  | @strip p prev triple ih =>
    by_cases h : 2*(j+1) ≤ b.knot p
    · have h₀ : a.u j ≤ b.pos p := (compare_grid hn).mpr (by omega)
      have h₁ : a.u (j+1) ≤ b.pos p := (compare_grid hn).mpr h
      rw [read,ite_eq_right (show b.right (p+2) ≠ 0 by rw [triple.second]; decide),Nat.add_sub_cancel,ite_eq_left h₀] at hp
      rw [read,ite_eq_right (show b.right (p+2) ≠ 0 by rw [triple.second]; decide),Nat.add_sub_cancel,ite_eq_left h₁] at hq
      exact ih h hp hq
    have := prev.even
    have h₀ : b.pos p ≤ a.u j := (compare_pos hn).mpr (by omega)
    have h₁ : b.pos p ≤ a.u (j+1) := (compare_pos hn).mpr (by omega)
    rw [triple.read_eq prev v h₀] at hp
    rw [triple.read_eq prev v h₁] at hq
    exact triple.across v ht hs hb h₀ ((compare_grid hn).mpr hj) hp hq

end Sharp.Windows.StripDP.NatControl.Band
