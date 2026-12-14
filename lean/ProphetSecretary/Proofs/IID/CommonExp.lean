module

public import ProphetSecretary.Proofs.IID.CommonFP
public import ProphetSecretary.Proofs.Fixed.Series
import Mathlib.Tactic.Ring

/-! Evaluate the exponential series at a quarter of the argument,
round to the fixed point scale, then square twice. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Common.FP
open Sharp.Fixed.Cutoff

def expLo (a : ℕ) :=
  let v := lo (expNum a (4*S) 15) (den (4*S))
  let w := dn v v
  dn w w

def expHi (a : ℕ) :=
  let v := hi (expNum a (4*S) 15 + 2*a^15) (den (4*S))
  let w := up v v
  up w w

private theorem round_ratio {n d : ℕ} {x : ℝ} (hd : 0 < d)
    (hx : (q n d).rep x) : x ∈ Icc (val (lo n d)) (val (hi n d)) := by
  have he : val n / val d = x := by
    simp only [Q.rep,q,Int.cast_natCast] at hx
    unfold val
    rw [div_div_div_cancel_right₀ S_pos.ne']
    exact (div_eq_iff (Nat.cast_pos.mpr hd).ne').mpr hx
  rw [← he]
  exact ⟨lo_le _ _,le_hi _ _⟩

private theorem series_bounds (a d : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    exp ((a:ℝ)/d) ∈ Icc (val (lo (expNum a d 15) (den d)))
      (val (hi (expNum a d 15 + 2*a^15) (den d))) := by
  have hh : 0 < den d := Nat.mul_pos (pow_pos hd _) (Nat.factorial_pos _)
  have he := Fixed.Cutoff.exp_bounds (x:=(a:ℝ)/d)
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast ha)⟩
  have hl := round_ratio (n:=expNum a d 15) hh (lower_rep hd)
  have hu := round_ratio (n:=expNum a d 15 + 2*a^15) hh (upper_rep hd)
  exact ⟨hl.1.trans he.1,he.2.trans hu.2⟩

private theorem double_exp {a : ℝ} {l r : ℕ} (h : exp a ∈ Icc (val l) (val r)) :
    exp (a+a) ∈ Icc (val (dn l l)) (val (up r r)) := by
  rw [exp_add]
  exact ⟨dn_of h.1 h.1,up_of h.2 h.2 (exp_pos _).le⟩

theorem exp_bounds (a : ℕ) (ha : a ≤ 4*S) :
    exp (val a) ∈ Icc (val (expLo a)) (val (expHi a)) := by
  have hh := double_exp (double_exp (series_bounds a (4*S) (Nat.mul_pos (by decide) S_nat) ha))
  let t := (a:ℝ)/((4*S : ℕ):ℝ)
  have he : t+t+(t+t) = val a := by
    unfold t val
    push_cast
    rw [div_mul_eq_div_div]
    ring
  rw [← he]
  exact hh

end Sharp.IID.Common.FP
