module

public import ProphetSecretary.Proofs.IID.UpperMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open Real Set MeasureTheory

namespace Sharp.IID.Upper

/-- Rate times length in the quantile variable, in units of 1/B. -/
def len (l r : ℕ) := rate * (r-l)

noncomputable section

def mass (l r : ℕ) := (len l r:ℝ) / B
def discount (l : ℕ) := Real.exp (-mass l size)
def part (l r : ℕ) (f : Coeffs) :=
  mass l r * discount l * weighted (len l r) f

/-- iid/upper-bound.tex, equation (upperprophet), with the integral
split at the joins and each piece parameterized by z in [0,1]. -/
def Pstar := 1 + d * discount 0 + part 0 e₁ q0 + part e₁ e₂ q1 + part e₂ size q2

def prophetLower : ℝ := 1.99368157245846325439643534349252996380
def onlineUpper : ℝ := 1.44070484605476048294736829101710419568

theorem part_lower {f : Coeffs} {l r A J : ℕ} (hf : f.length ≤ 23)
    (h0 : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ piece f z)
    (hA : (A:ℝ)/R ≤ discount l)
    (hJ : (J:ℤ)*T*M*base ≤ (R:ℤ)*terms (len l r) (moment f) 46) :
    mass l r * ((A:ℝ)/R) * ((J:ℝ)/R) ≤ part l r f := by
  have hm : 0 ≤ mass l r := by unfold mass; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA hm) (moment_lower hf h0 hJ)
    (by positivity) (mul_nonneg hm (Real.exp_pos _).le)

def A0 : ℕ := 6655463589061214695802755473414439597464496079
def A1 : ℕ := 7259357338711541215416106713827837336634160339
def A2 : ℕ := 9454351029165728200414736469844098464879093108
def J0 : ℕ := 13004688720088410822962779099718508061112776663
def J1 : ℕ := 15316383523096751449343520869002582330937762122
def J2 : ℕ := 14650365071927906198528567346977243966466796693

theorem discount0 : (A0:ℝ)/R ≤ discount 0 :=
  exp_lower (x:=len 0 size) (by decide +kernel) (by decide +kernel)
theorem discount1 : (A1:ℝ)/R ≤ discount e₁ :=
  exp_lower (x:=len e₁ size) (by decide +kernel) (by decide +kernel)
theorem discount2 : (A2:ℝ)/R ≤ discount e₂ :=
  exp_lower (x:=len e₂ size) (by decide +kernel) (by decide +kernel)

theorem higher0 {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : d < piece q0 z :=
  starts.trans_le ((piece_strict bern0).monotoneOn (left_mem_Icc.mpr zero_le_one) hz hz.1)

theorem higher1 {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : d < piece q1 z := by
  have hh := higher0 (right_mem_Icc.mpr zero_le_one)
  rw [joins.1] at hh
  exact hh.trans_le ((piece_strict bern1).monotoneOn (left_mem_Icc.mpr zero_le_one) hz hz.1)

theorem higher2 {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : d < piece q2 z := by
  have hh := higher1 (right_mem_Icc.mpr zero_le_one)
  rw [joins.2] at hh
  exact hh.trans_le ((piece_strict bern2).monotoneOn (left_mem_Icc.mpr zero_le_one) hz hz.1)

theorem prophet_bound : prophetLower ≤ Pstar := by
  have h0 := part_lower (f:=q0) (r:=e₁) (J:=J0) (by decide)
    (fun _ hz => (d_pos.trans (higher0 hz)).le) discount0 (by decide +kernel)
  have h1 := part_lower (f:=q1) (r:=e₂) (J:=J1) (by decide)
    (fun _ hz => (d_pos.trans (higher1 hz)).le) discount1 (by decide +kernel)
  have h2 := part_lower (f:=q2) (r:=size) (J:=J2) (by decide)
    (fun _ hz => (d_pos.trans (higher2 hz)).le) discount2 (by decide +kernel)
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add
    (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left discount0 d_pos.le)) h0) h1) h2)
  norm_num [prophetLower,d,anchor,mass,len,A0,A1,A2,J0,J1,J2,R,B,e₁,e₂,size,base,rate]

theorem strict_gap : onlineUpper < upper * Pstar := by
  exact lt_of_lt_of_le (by norm_num [onlineUpper,upper,prophetLower])
    (mul_le_mul_of_nonneg_left prophet_bound (show 0 ≤ upper by norm_num [upper]))

end
end Sharp.IID.Upper
