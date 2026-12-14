module

public import ProphetSecretary.Proofs.Windows.StripBetween
public import ProphetSecretary.Proofs.Windows.StripEarlyEuler
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The table test for a fixed decision path. The estimate on -log q
uses the actual lower probability endpoint of the row. Rows without
the additional lower bound use zero in its place. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip
open Exact StripDP StripChord

def gInt (base : Bool) : ℤ := if base then 720000000 else 722635390

theorem reward_eq (base : Bool) : reward base = (gInt base:ℝ)/S := by
  cases base <;> norm_num [gInt,reward,S]

def logTest (r : Row) (L : ℤ) := expOK (-(L:ℚ)/S) 0 ((r.lo:ℚ)/S)

theorem logTest_sound {r : Row} {L : ℤ} {q : ℝ} (h : logTest r L = true)
    (hq : val r.lo ≤ q) : -log q ≤ (L:ℝ)/S := by
  have hh := (exp_sound h).2
  push_cast at hh
  have he : exp (-((L:ℝ)/S)) ≤ q := by
    rw [← neg_div]
    refine hh.trans ?_
    norm_num [val,S] at hq ⊢
    exact hq
  have hp := Real.log_le_log (exp_pos _) he
  rw [Real.log_exp] at hp
  linarith only [hp]

structure ProfileTest (a : Test) (r : Row) where
  d : Tables
  v : Vertices
  g : ℚ
  active : Bool
  lambda : ℤ
  target : (g:ℝ) = reward r.base
  start : Exact.Covers g v
  valid : d.check g v r.path = true
  mesh : d.OnGrid a
  bonus : active = true → logTest r lambda = true
  early : ∀ i, d.early i = if active then Early.early (gInt r.base) lambda i else 0
  discount : Discount a

variable {a : Test} {r : Row}

theorem ProfileTest.sound (p : ProfileTest a r) (ha : a.valid)
    (hg : a.g = reward r.base) (hl : a.q₀ = val r.lo) (hr : a.q₁ = val r.hi)
    {k : ℕ} (A : System k) (D : Fin k) (d q β : ℝ) (hs : A.hypotheses D d q β)
    (ht : 1 < A.time 1) (hm : r.matches A.F A.g q β) :
    a.p.between a.g A.F ∧ KernelBound a A.F := by
  have hg' := hm.1.symm.trans (reward_eq r.base)
  have he : A.g ≤ 0.75 := by
    rw [← hm.1]
    unfold reward
    split <;> norm_num
  have hb : a.p.between a.g A.F := by
    apply Tables.between p.valid p.mesh p.start p.target ha hs.1 ht hm
    intro i hi
    rw [p.early]
    exact Early.early_if_le hs hg' he
      (fun hh => logTest_sound (p.bonus hh) hm.2.2.1.1) hi.2
  have hq : q ∈ Icc a.q₀ a.q₁ := by rw [hl,hr]; exact hm.2.2.1
  exact ⟨hb,p.discount.kernel hs.1 ha (hg.trans hm.1) hb hq⟩

end Sharp.Windows.Strip
