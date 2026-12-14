module

public import ProphetSecretary.Proofs.Windows.StripChordMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The integer mean bound of tools/window_envelope.py at order five.
Ordinates are measured in units of 10⁻⁹. The geometric ratio and the
integral factor use units of 10⁻¹³. Every division rounds upward. -/

@[expose] public section
open Real Set MeasureTheory
namespace Sharp.Windows.StripChord

def S : ℤ := 10^9
def V : ℤ := 10^13

def up (a b : ℤ) := -((-a) / b)
def zUp (u v : ℤ) := up (V*(u-v)^2) ((u+v)^2)
def step (z : ℤ) (j : ℕ) (h : ℤ) := up V (2*j+1) + up (h*z) V
def factor (z : ℤ) :=
  let h := up (V*V) (11*(V-z))
  step z 0 (step z 1 (step z 2 (step z 3 (step z 4 h))))

def meanUpper (u v : ℤ) := up (2*u*v*factor (zUp u v)) ((u+v)*V)

theorem S_pos : (0:ℝ) < S := by norm_num [S]
theorem V_pos : (0:ℝ) < V := by norm_num [V]

private theorem round_up (a b : ℤ) (hb : (0:ℝ) < b) :
    (a:ℝ) / b ≤ (up a b : ℝ) := by
  apply (div_le_iff₀ hb).mpr
  have hn : b ≠ 0 := (Int.cast_ne_zero.mp hb.ne')
  have hu : a ≤ up a b * b := by
    rw [up,neg_mul]
    exact le_neg.mpr (Int.ediv_mul_le _ hn)
  exact_mod_cast hu

variable {u v Z : ℤ} {z : ℝ}

theorem zUp_le (hu : (0:ℝ) < u) (hv : (0:ℝ) < v) :
    (V:ℝ)*ratio ((u:ℝ)/S) ((v:ℝ)/S) ≤ zUp u v := by
  have h := round_up (V*(u-v)^2) ((u+v)^2) (by
    push_cast; exact sq_pos_of_pos (add_pos hu hv))
  push_cast at h
  have hs := S_pos
  have hsum := add_pos hu hv
  unfold zUp ratio
  rw [← sub_div,← add_div,div_div_div_cancel_right₀ hs.ne',div_pow,← mul_div_assoc]
  exact h

private theorem top_bound (hz : z ∈ Ico (0:ℝ) 1) (hZ : (V:ℝ)*z ≤ Z) (ht : Z < V) :
    (V:ℝ)*moment z 5 ≤ up (V*V) (11*(V-Z)) := by
  have hV := V_pos
  have hv : (0:ℝ) < V - (Z:ℝ) := sub_pos.mpr (by exact_mod_cast ht)
  have he := round_up (V*V) (11*(V-Z)) (by push_cast; positivity)
  push_cast at he
  refine le_trans (mul_le_mul_of_nonneg_left (moment_top hz 5) hV.le) (le_trans ?_ he)
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*5+1 = 11 by norm_num]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀
    (mul_pos (by norm_num) (sub_pos.mpr hz.2)) (mul_pos (by norm_num) hv)]
  linarith only [mul_le_mul_of_nonneg_left hZ hV.le]

private theorem step_bound (hz : z ∈ Ico (0:ℝ) 1) (hZ : (V:ℝ)*z ≤ Z)
    (j : ℕ) {h : ℤ} (hh : (V:ℝ)*moment z (j+1) ≤ h) :
    (V:ℝ)*moment z j ≤ step Z j h := by
  have hV := V_pos
  have hn := moment_nonneg hz (j+1)
  have he := round_up V (2*j+1) (by push_cast; positivity)
  have hp := round_up (h*Z) V hV
  push_cast at he hp
  rw [moment_succ hz,step,Int.cast_add,mul_add,← mul_div_assoc,mul_one]
  refine add_le_add he (le_trans ?_ hp)
  rw [le_div_iff₀ hV]
  have hi := mul_le_mul hh hZ (mul_nonneg hV.le hz.1) ((mul_nonneg hV.le hn).trans hh)
  linarith only [hi]

theorem factor_bound (hz : z ∈ Ico (0:ℝ) 1) (hZ : (V:ℝ)*z ≤ Z) (ht : Z < V) :
    (V:ℝ)*moment z 0 ≤ factor Z :=
  step_bound hz hZ 0 (step_bound hz hZ 1 (step_bound hz hZ 2
    (step_bound hz hZ 3 (step_bound hz hZ 4 (top_bound hz hZ ht)))))

theorem mean_bound (hu : (0:ℝ) < u) (hv : (0:ℝ) < v) (ht : zUp u v < V) :
    2*((u:ℝ)/S)*((v:ℝ)/S)/((u:ℝ)/S+(v:ℝ)/S) * moment (ratio ((u:ℝ)/S) ((v:ℝ)/S)) 0 ≤
      (meanUpper u v:ℝ)/S := by
  have hs := S_pos
  have hV := V_pos
  have hp := add_pos hu hv
  have hm := factor_bound (ratio_mem (div_pos hu hs) (div_pos hv hs)) (zUp_le hu hv) ht
  have he := round_up (2*u*v*factor (zUp u v)) ((u+v)*V) (by push_cast; positivity)
  push_cast at he
  apply (le_div_iff₀ hs).mpr
  refine le_trans ?_ he
  apply (le_div_iff₀ (mul_pos hp hV)).mpr
  rw [← add_div]
  field_simp
  linarith only [hm]

/-- The rounded mean bounds the integral on a unit interval. -/
theorem mean_upper (hu : (0:ℝ) < u) (hv : (0:ℝ) < v) (ht : zUp u v < V) :
    (∫ t in (0:ℝ)..1, chord ((u:ℝ)/S) ((v:ℝ)/S) t) ≤ (meanUpper u v:ℝ)/S := by
  rw [mean_eq (div_pos hu S_pos) (div_pos hv S_pos)]
  exact mean_bound hu hv ht

/-- Upper ordinates at two points give an upper area on the whole segment. -/
theorem integral_upper {n : ℕ} {A : System n} {x y : ℝ}
    (ha : A.base) (hx : x ∈ unit) (hy : y ∈ unit) (hxy : x ≤ y)
    (hu : A.F x ≤ (u:ℝ)/S) (hv : A.F y ≤ (v:ℝ)/S) (hz : zUp u v < V) :
    (∫ t in x..y, A.F t) ≤ (y-x)*((meanUpper u v:ℝ)/S) := by
  have hp := (div_pos_iff_of_pos_right S_pos).mp ((F_pos ha hx).trans_le hu)
  have hq := (div_pos_iff_of_pos_right S_pos).mp ((F_pos ha hy).trans_le hv)
  exact (area_le ha hx hy hxy hu hv).trans
    (mul_le_mul_of_nonneg_left (mean_bound hp hq hz) (sub_nonneg.mpr hxy))

end Sharp.Windows.StripChord
