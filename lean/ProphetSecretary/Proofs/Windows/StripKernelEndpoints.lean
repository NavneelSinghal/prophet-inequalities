module

public import ProphetSecretary.Proofs.Windows.StripKernelError
public import ProphetSecretary.Proofs.Windows.StripKernelJoin
import all ProphetSecretary.Proofs.Windows.StripMomentInduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer prefix sums determine both vertical displacements and
the common positive denominator. The safety check at the top right
corner suffices for both anchors and the entire probability range. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set Single Kernel PackedMoment
open Sharp.Windows.Strip
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

structure Ready (p : Input) (row : Row) (s : Receipt) : Prop where
  valid : (p.full row).valid
  header : s.header = true
  span : Span (s.check p) 0 4000

variable {s : Receipt} {p : Input} {row : Row} {z : Poly.Strip} {u : ℝ} {i : ℕ}

theorem Ready.prefix (h : Ready p row s) (hi : i ≤ 4000) :
    (∫ x in (0:ℝ)..(p.full row).t i, (p.full row).p.L x) = (s.P i:ℝ)/8000000000000 := by
  rw [← Receipt.numerator_eq h.header h.span hi]
  have e := PackedMoment.numerator_eq h.valid hi
  unfold Exact at e
  rw [e]
  ring

theorem Ready.integrable (h : Ready p row s) (hi : i ≤ 4000) :
    IntervalIntegrable (p.full row).p.L MeasureTheory.volume 0 ((p.full row).t i) := by
  have v : Grid.Valid (p.full row) := ⟨h.valid⟩
  exact (v.hp.1.1.mono (uIcc_subset_Icc (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩)
    (v.t_unit hi))).intervalIntegrable

theorem Ready.ordinate (h : Ready p row s) (hi : i ≤ 4000) :
    (p.full row).p.L ((p.full row).t i) = (PackedMoment.ordinate p i:ℝ)/10^9 := by
  simpa only [show (10:ℝ)^9 = 1000000000 by norm_num] using PackedMoment.ordinate_eq h.valid hi

theorem Strip.prob (hl : Lanes.Valid z.l z.r) (hu : u ∈ Icc (0:ℝ) 1) :
    z.b u ∈ Icc (0:ℝ) z.p1 := by
  have hu₀ := hu.1
  have hu₁ := sub_nonneg.mpr hu.2
  have hb : ((z.l-1:ℕ):ℝ) ≤ ((z.r-1:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right hl.2.1 _)
  unfold Strip.b Strip.p1 lin
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  linarith only [mul_le_mul_of_nonneg_right hb hu₁]

def Strip.checkErrors (z : Poly.Strip) (p : Input) (s : Receipt) :=
  z.errorsOK (ordinate p z.left) (ordinate p z.right) (s.P z.left) (s.P z.right)

theorem Ready.errors (h : Ready p row s) (hl : Lanes.Valid z.l z.r)
    (hu : u ∈ Icc (0:ℝ) 1) (hw : z.left < z.right) (hi : z.right ≤ 4000)
    (hc : z.checkErrors p s = true) :
    (∃ r v, ErrorsAt (p.full row) z u r v) ∧
    z.b u * s.P z.left ≤ 6400000000000 ∧ z.b u * s.P z.right ≤ 6400000000000 := by
  have he := Strip.errors (z:=z) (L₀:=PackedMoment.ordinate p z.left) (L₁:=PackedMoment.ordinate p z.right)
    (P₀:=s.P z.left) (P₁:=s.P z.right) hc
  have h₀ := h.ordinate (hw.le.trans hi)
  have h₁ := h.ordinate hi
  have hm := Strip.prob hl hu
  have hx := he.shift_of_prefix h₀ h₁ (h.integrable (hw.le.trans hi))
    (h.integrable hi) (h.prefix (hw.le.trans hi)) (h.prefix hi)
  have hs : z.b u * ((s.P z.right:ℝ)/8000000000000) ≤ z.p1 * ((s.P z.right:ℝ)/8000000000000) :=
    mul_le_mul_of_nonneg_right hm.2 (by positivity)
  have hp := he.safe
  have hh : z.b u * s.P z.right ≤ 6400000000000 := by linarith only [hs,hp]
  have hlt : s.P z.left < s.P z.right := by
    simp only [Strip.checkErrors,Strip.errorsOK,decide_eq_true_eq] at hc
    exact hc.2.2.1
  refine ⟨⟨_,_,?_,?_,he.time,he.mass,hx⟩,
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt.le) hm.1).trans hh,hh⟩
  · rw [h₀]
    exact mul_le_mul_of_nonneg_right hm.2 (by positivity)
  · rw [ζ,h.prefix hi]
    apply one_div_le_one_div_of_le
    · linarith only [hp]
    · exact sub_le_sub_left hs _

end Sharp.Windows.StripDP.Poly
