module

public import ProphetSecretary.Proofs.Windows.StripKernelScale
public import ProphetSecretary.Proofs.Windows.StripKernelChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact scalar checks for displacing the three moment chords. The
ordinates of L use units of 10⁻⁹. The prefix integrals use units of
1/(8000·10⁹), as in the integer trapezoid sums. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly.Strip
open Kernel

/-- After clearing denominators the upper reciprocal is B/d and the
coefficient multiplying the left ordinate is absorbed into m. -/
def errorsOK (z : Strip) (L₀ L₁ P₀ P₁ : ℕ) : Bool :=
  let B := 8000000000000000
  let D := 1000000000000
  let t := (z.r-1)*P₁
  let d := B-t
  let m := (z.r-1)*L₀
  let n := z.right-z.left
  let c := m*z.right*B
  let w := m*n^2*2^50
  let base := 8*D^2*4000^3
  decide (z.left < z.right ∧ L₁ ≤ L₀ ∧ P₀ < P₁ ∧
    5*t ≤ 4*B ∧
    w*(D*4000*d^2 + c*(d+B)) ≤ z.et*base*d^2 ∧
    2*w*(D*4000*d^3 + c*(d^2+d*B+B^2)) ≤ z.ea*base*d^3 ∧
    n*(L₀-L₁)*2^50 ≤ z.ec*2*(P₁-P₀))

def lo (z : Strip) := (z.left:ℝ)/4000
def hi (z : Strip) := (z.right:ℝ)/4000
def p1 (z : Strip) := ((z.r-1:ℕ):ℝ)/1000

structure Errors (z : Strip) (L₀ L₁ P₀ P₁ : ℕ) : Prop where
  width : z.lo < z.hi
  safe : z.p1 * (P₁/8000000000000:ℝ) ≤ 4/5
  time : errorT z.lo z.hi (z.p1*(L₀/10^9)) (1/(1-z.p1*(P₁/8000000000000))) ≤ z.et/Q
  mass : errorA z.lo z.hi (z.p1*(L₀/10^9)) (1/(1-z.p1*(P₁/8000000000000))) ≤ z.ea/Q
  correction : (z.hi-z.lo)*((L₀:ℝ)/10^9-L₁/10^9) /
    (4*((P₁:ℝ)/8000000000000-P₀/8000000000000)) ≤ z.ec/Q

variable {z : Strip} {L₀ L₁ P₀ P₁ : ℕ}

theorem Errors.shift (h : Errors z L₀ L₁ P₀ P₁) {G : Fn}
    (h₀ : G z.lo = (L₀:ℝ)/10^9) (h₁ : G z.hi = (L₁:ℝ)/10^9)
    (hp : (∫ u in z.lo..z.hi, G u) = (P₁:ℝ)/8000000000000-P₀/8000000000000) :
    Kernel.Flow.shift G z.lo z.hi ≤ z.ec/Q := by
  rw [Kernel.Flow.shift,h₀,h₁,hp]
  exact h.correction

theorem Errors.shift_of_prefix (h : Errors z L₀ L₁ P₀ P₁) {G : Fn}
    (h₀ : G z.lo = (L₀:ℝ)/10^9) (h₁ : G z.hi = (L₁:ℝ)/10^9)
    (hi₀ : IntervalIntegrable G MeasureTheory.volume 0 z.lo)
    (hi₁ : IntervalIntegrable G MeasureTheory.volume 0 z.hi)
    (hp₀ : (∫ u in (0:ℝ)..z.lo, G u) = (P₀:ℝ)/8000000000000)
    (hp₁ : (∫ u in (0:ℝ)..z.hi, G u) = (P₁:ℝ)/8000000000000) :
    Kernel.Flow.shift G z.lo z.hi ≤ z.ec/Q := by
  apply h.shift h₀ h₁
  rw [← hp₀,← hp₁,intervalIntegral.integral_interval_sub_left hi₁ hi₀]

private theorem time_bound {l h m d t : ℝ} (hd : 0 < d)
    (hx : m*(h-l)^2*2^50 *
      (1000000000000*4000*d^2 + m*h*8000000000000000*(d+8000000000000000)) ≤
      t*(8*1000000000000^2*4000^3)*d^2) :
    errorT (l/4000) (h/4000) (m/1000000000000) (8000000000000000/d) ≤ t/Q := by
  unfold errorT Flow.bound₃ Q
  field_simp
  linarith only [hx]

private theorem mass_bound {l h m d t : ℝ} (hd : 0 < d)
    (hx : 2*(m*(h-l)^2*2^50) *
      (1000000000000*4000*d^3 + m*h*8000000000000000*
        (d^2+d*8000000000000000+8000000000000000^2)) ≤
      t*(8*1000000000000^2*4000^3)*d^3) :
    errorA (l/4000) (h/4000) (m/1000000000000) (8000000000000000/d) ≤ t/Q := by
  unfold errorA Flow.bound₄ Q
  field_simp
  linarith only [hx]

private theorem correction_bound {l h x y p q t : ℝ} (hp : p < q)
    (hx : (h-l)*(x-y)*2^50 ≤ t*2*(q-p)) :
    (h/4000-l/4000)*(x/10^9-y/10^9)/(4*(q/8000000000000-p/8000000000000)) ≤
      t/Q := by
  rw [div_le_iff₀ (by linarith : 0 < 4*(q/8000000000000-p/8000000000000))]
  unfold Q
  linarith only [hx]

theorem errors (h : z.errorsOK L₀ L₁ P₀ P₁ = true) : Errors z L₀ L₁ P₀ P₁ := by
  unfold errorsOK at h
  obtain ⟨hw,hL,hP,ht,hT,hA,hC⟩ := of_decide_eq_true h
  have hd : (z.r-1)*P₁ < 8000000000000000 := by omega
  have hx := (Nat.cast_lt (α:=ℝ)).mpr hd
  have hu := (Nat.cast_le (α:=ℝ)).mpr ht
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr hT
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr hA
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr hC
  simp only [Nat.cast_sub hd.le,Nat.cast_sub hw.le,Nat.cast_sub hL,Nat.cast_sub hP.le,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at hx hu h₀ h₁ h₂
  have hr : z.p1*(L₀/10^9) = (↑(z.r-1:ℕ):ℝ)*L₀/1000000000000 := by
    unfold p1; ring
  have hv : 1/(1-z.p1*(P₁/8000000000000)) =
      8000000000000000 / (8000000000000000 - (↑(z.r-1:ℕ):ℝ)*P₁) := by
    unfold p1
    rw [show 1-↑(z.r-1:ℕ)/1000*((P₁:ℝ)/8000000000000) =
      (8000000000000000 - ↑(z.r-1:ℕ)*(P₁:ℝ))/8000000000000000 by ring,div_div_eq_mul_div]
    rw [one_mul]
  refine ⟨div_lt_div_of_pos_right (Nat.cast_lt.mpr hw) (by norm_num),?_,?_,?_,?_⟩
  · unfold p1
    linarith only [hu]
  · rw [hr,hv]
    exact time_bound (sub_pos.mpr hx) h₀
  · rw [hr,hv]
    exact mass_bound (sub_pos.mpr hx) h₁
  · exact correction_bound (Nat.cast_lt.mpr hP) h₂

end Sharp.Windows.StripDP.Poly.Strip
