module

public import ProphetSecretary.Proofs.Windows.StripChord
public import ProphetSecretary.Proofs.Windows.StripInitial
import Mathlib.Tactic.Linarith

/-! The integer tests in tools/window_envelope.py CERT. Indices run from
0 to 4000, with coarse values at every fortieth point. Only the upper
bound zUp < V needs to be checked for the rounded mean. Positivity of
both endpoints follows from the profile inequalities under consideration. -/

@[expose] public section
open Real Set
namespace Sharp.Windows.StripChord
variable {n : ℕ} {A : System n} {L U cum : ℕ → ℤ} {i j : ℕ} {v : ℤ}

structure Coarse (A : System n) (L U : ℕ → ℤ) : Prop where
  base : A.base
  time : 1 < A.time 1
  lo : ∀ j ≤ 100, (L j:ℝ)/S ≤ A.F ((↑(40*j:ℕ):ℝ)/4000)
  hi : ∀ j ≤ 100, A.F ((↑(40*j:ℕ):ℝ)/4000) ≤ (U j:ℝ)/S

def prepOK (U cum : ℕ → ℤ) : Bool :=
  decide (cum 0 = 0) && (List.range 100).all fun j =>
    decide (zUp (U j) (U (j+1)) < V ∧ cum (j+1) = cum j + 40*meanUpper (U j) (U (j+1)))

def area (U cum : ℕ → ℤ) (i : ℕ) (v : ℤ) (a b : ℕ) : Bool :=
  let sum := cum a + ((i:ℤ)-40*a)*meanUpper (U a) v +
    (40*(b:ℤ)-i)*meanUpper v (U b) + cum 100 - cum b
  decide (b ≤ 100 ∧ a < b ∧ 40*a ≤ i ∧ i ≤ 40*b ∧
    zUp (U a) v < V ∧ zUp v (U b) < V ∧ sum ≤ 4000*S)

def clash (L U : ℕ → ℤ) (i : ℕ) (v : ℤ) (k a : ℕ) : Bool :=
  let t := 40*k
  let p := 40*a
  decide (k ≤ 100) &&
    if i = t then decide (v < L k)
    else decide (a ≤ 100 ∧ min i p ≤ t ∧ t ≤ max i p ∧ p ≠ i ∧
      |(i:ℤ)-p| *v*U a < L k*(|(t:ℤ)-i| *v + |(t:ℤ)-p| *U a))

theorem tick_mem (hi : i ≤ 4000) : (i:ℝ)/4000 ∈ unit := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4000),one_mul]
    exact_mod_cast hi

theorem tick_mono (h : i ≤ j) : (i:ℝ)/4000 ≤ (j:ℝ)/4000 :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem inherit_le (ha : A.base) (hij : i ≤ j) (hj : j ≤ 4000)
    (hv : (v:ℝ)/S ≤ A.F ((j:ℝ)/4000)) :
    (v:ℝ)/S ≤ A.F ((i:ℝ)/4000) :=
  hv.trans (Strip.Exact.profile_anti ha (tick_mem (hij.trans hj)) (tick_mem hj) (tick_mono hij))

/-- The starting lower bound before a bisection. The coarse lower bound
is used only when the fine index is itself a coarse point. -/
def inherited (L : ℕ → ℤ) (i : ℕ) (prev early : ℤ) :=
  if i%40 = 0 then max (max prev early) (L (i/40)) else max prev early

theorem inherited_sound (h : Coarse A L U) (hi : i ≤ 4000)
    {prev early : ℤ} (hp : (prev:ℝ)/S ≤ A.F ((i:ℝ)/4000))
    (he : (early:ℝ)/S ≤ A.F ((i:ℝ)/4000)) :
    (inherited L i prev early:ℝ)/S ≤ A.F ((i:ℝ)/4000) := by
  have hp' := (div_le_iff₀ S_pos).mp hp
  have he' := (div_le_iff₀ S_pos).mp he
  rw [div_le_iff₀ S_pos,inherited]
  split
  next hh =>
    have hl := h.lo (i/40) (by omega)
    rw [show 40*(i/40) = i by omega] at hl
    rw [Int.cast_max,Int.cast_max]
    exact max_le (max_le hp' he') ((div_le_iff₀ S_pos).mp hl)
  next =>
    rw [Int.cast_max]
    exact max_le hp' he'

end Sharp.Windows.StripChord
