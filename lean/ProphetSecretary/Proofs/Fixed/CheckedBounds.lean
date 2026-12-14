module

public import ProphetSecretary.Proofs.Fixed.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conversion from the integer tests to the real inequalities on the
corners in fix-num.tex:23–28. The lower endpoint for q is evaluated
at the larger rate, and the upper endpoint at the smaller rate. -/

open Real Set

@[expose] public section
noncomputable section
namespace Sharp.Fixed.Cutoff

def vL (x : ℝ) := (lower (x*0.9)-1)/x
def vH (x : ℝ) := (upper (x*0.9)-1)/x
def qL (x : ℝ) := 1/upper x
def qH (x : ℝ) := 1/lower x
def T (x : ℝ) := upper x-1
def B (x : ℝ) := altLog (0.723*x)/x
def H (v z : ℝ) := (0.723-0.277*v)/(1-0.723*(1-z)+0.277*v*(1-z))

def Good (x y : ℝ) : Prop :=
  vH y < lower x ∧ 0 < vL x ∧ vL x < vH y ∧ vH y < 2 ∧
  0.1 < vL x*(1+(1-qH x)*H (vH y) (qH x)) -
    T y*H (vL x) (qL y) - (1+T y/2)*B x

theorem denom_pos {v z : ℝ} (hv : 0 ≤ v) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < 1-0.723*(1-z)+0.277*v*(1-z) := by
  linarith only [hz.1, mul_nonneg hv (sub_nonneg.mpr hz.2)]

theorem qH_range {x : ℝ} (hx : 0 ≤ x) : qH x ∈ Icc (0:ℝ) 1 := by
  have h := one_le_lower hx
  have hp := zero_lt_one.trans_le h
  exact ⟨(one_div_pos.mpr hp).le, (div_le_one hp).mpr h⟩

theorem qL_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : qL x ∈ Icc (0:ℝ) 1 := by
  have h := (Real.one_le_exp hx.1).trans (exp_bounds hx).2
  have hp := zero_lt_one.trans_le h
  exact ⟨(one_div_pos.mpr hp).le, (div_le_one hp).mpr h⟩

private theorem rep_one : one.rep 1 := by norm_num [Q.rep, one, q]
private theorem rep_two : (q 2 1).rep 2 := by norm_num [Q.rep, q]

private theorem cap_rep {a b : Q} {v z : ℝ} (ha : a.rep v) (hb : b.rep z)
    (hv : 0 ≤ v) (hz : z ∈ Icc (0:ℝ) 1) : (cap a b).rep (H v z) := by
  have hc : c.rep 0.723 := by norm_num [Q.rep, c, q]
  have hc' : (one-c).rep 0.277 := by
    rw [show (0.277:ℝ) = 1-0.723 by norm_num]
    exact rep_one.minus hc
  exact (hc.minus (hc'.times ha)).over
    ((rep_one.minus (hc.times (rep_one.minus hb))).plus
      ((hc'.times ha).times (rep_one.minus hb))) (denom_pos hv hz).ne'

theorem certified {i : ℕ} (h₁ : 40 ≤ i) (h₂ : i < 650) :
    Good (i/1000) (((i:ℝ)+1)/1000) := by
  let x : ℝ := i/1000
  let y : ℝ := ((i:ℝ)+1)/1000
  have hi : (40:ℝ) ≤ i := by exact_mod_cast h₁
  have hi' : (i:ℝ) < 650 := by exact_mod_cast h₂
  have hx : 0 < x := by unfold x; linarith
  have hy : 0 < y := by unfold y; linarith
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.le, by unfold y; linarith⟩
  have h := cell_ok h₁ h₂
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hw, hu⟩, huw⟩, hw'⟩, _⟩, _⟩, _⟩, hgap⟩ := h
  have hxr : (q i 1000).rep x := by norm_num [Q.rep, q, x]
  have hyr : (q (i+1) 1000).rep y := by norm_num [Q.rep, q, y]
  have ex : (elo i 1000).rep (lower x) := by
    simpa [x] using lower_rep (x := i) (d := 1000) (by decide)
  have ey : (ehi (i+1) 1000).rep (upper y) := by
    simpa [y] using upper_rep (x := i+1) (d := 1000) (by decide)
  have u₀ : (elo (9*i) 10000).rep (lower (x*0.9)) := by
    have e : x*0.9 = ((9*i:ℕ):ℝ)/((10000:ℕ):ℝ) := by unfold x; push_cast; ring
    rw [e]; exact lower_rep (by decide)
  have w₀ : (ehi (9*(i+1)) 10000).rep (upper (y*0.9)) := by
    have e : y*0.9 = ((9*(i+1):ℕ):ℝ)/((10000:ℕ):ℝ) := by unfold y; push_cast; ring
    rw [e]; exact upper_rep (by decide)
  have b₀ : (logs (723*i) 1000000).rep (altLog (0.723*x)) := by
    have e : 0.723*x = ((723*i:ℕ):ℝ)/((1000000:ℕ):ℝ) := by unfold x; push_cast; ring
    rw [e]; exact log_rep (by decide)
  have u' := (u₀.minus rep_one).over hxr hx.ne'
  have w' := (w₀.minus rep_one).over hyr hy.ne'
  have hzero : (q 0 1).rep 0 := by norm_num [Q.rep, q]
  have hu' := hzero.lt u' hu
  have huw' := u'.lt w' huw
  refine ⟨w'.lt ex hw, hu', huw', w'.lt rep_two hw', ?_⟩
  have qh := rep_one.over ex (zero_lt_one.trans_le (one_le_lower hx.le)).ne'
  have ql := rep_one.over ey ((exp_pos y).trans_le (exp_bounds hy').2).ne'
  have hm := cap_rep w' qh (hu'.trans huw').le (qH_range hx.le)
  have hM := cap_rep u' ql hu'.le (qL_range hy')
  have t := ey.minus rep_one
  have hdec : (q 1 10).rep 0.1 := by norm_num [Q.rep, q]
  exact hdec.lt (((u'.times (rep_one.plus ((rep_one.minus qh).times hm))).minus
    (t.times hM)).minus ((rep_one.plus (t.over rep_two (by norm_num))).times
    (b₀.over hxr hx.ne'))) hgap

end Sharp.Fixed.Cutoff
