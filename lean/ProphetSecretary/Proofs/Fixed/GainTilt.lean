module

public import ProphetSecretary.Proofs.Fixed.GainBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The reweighting in fix.tex:399–463. Integrating the bounds on the
derivative of h over adjacent intervals gives its two secant estimates.
We apply them to z(s) = s(1-p)/h(s) to obtain the tangent bound on
the left of α and the chord bound on the right, including at atoms. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

def preTail (F : Reduction) (i : ℕ) (s : ℝ) := F.tail i (F.d+F.G*F.plan.U s)
def mass (F : Reduction) (i : ℕ) (s : ℝ) :=
  1-(∫ x in s..1, preTail F i x)-s*F.E.pᵢ i
def tilted (F : Reduction) (s : ℝ) (i : ℕ) := s*(1-F.E.pᵢ i)/mass F i s

variable {F : Reduction} {i : ℕ} {s t : ℝ}

theorem tilt_at (F : Reduction) : tilted F F.a = F.z := rfl

theorem U_zero (hp : F.standard) : F.plan.U 0 = 0 := by
  rcases hp with hl | ⟨ν,hν⟩
  · simp [hl.1,affine]
  · exact hν.2.2.2.2.1

section
variable (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1)) (hi : i ∈ F.labels)
include h hu hi

theorem pre_anti : AntitoneOn (preTail F i) (Icc 0 1) := by
  have := Loss.prob h hi
  intro s hs t ht hst
  exact measureReal_mono (Ioi_subset_Ioi
    (add_le_add_right (mul_le_mul_of_nonneg_left (hu hs ht hst) (scale_pos h).le) F.d))

theorem pre_int (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    IntervalIntegrable (preTail F i) volume s t := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hst]
  exact (pre_anti h hu hi).mono (Icc_subset_Icc hs ht)

include hp

theorem pre_mem (hs : s ∈ Icc 0 1) :
    preTail F i s ∈ Icc 0 (F.E.pᵢ i) := by
  have h₀ := hu (left_mem_Icc.mpr zero_le_one) hs hs.1
  rw [U_zero hp] at h₀
  exact tail_mem h hi (add_nonneg (d_pos h).le (mul_nonneg (scale_pos h).le h₀))

theorem mass_step (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    mass F i s - mass F i t ∈ Icc 0 ((t-s)*F.E.pᵢ i) := by
  have hst' := pre_int h hu hi hs ht hst
  have h₀ := intervalIntegral.integral_nonneg (μ := volume) hst
    (fun x hx => (pre_mem h hp hu hi ⟨hs.trans hx.1,hx.2.trans ht⟩).1)
  have h₁ := intervalIntegral.integral_mono_on hst hst' intervalIntegrable_const
    (fun x hx => (pre_mem h hp hu hi ⟨hs.trans hx.1,hx.2.trans ht⟩).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  unfold mass
  rw [← intervalIntegral.integral_add_adjacent_intervals hst'
    (pre_int h hu hi (hs.trans hst) le_rfl ht)]
  constructor <;> linarith only [h₀,h₁]

theorem mass_ge (hs : s ∈ Icc 0 1) : 1-F.E.pᵢ i ≤ mass F i s := by
  have hh := sub_nonneg.mp (mass_step h hp hu hi hs.1 le_rfl hs.2).1
  simpa [mass] using hh

theorem mass_pos (hs : s ∈ Icc 0 1) : 0 < mass F i s :=
  (sub_pos.mpr (success_mem h hi).2).trans_le (mass_ge h hp hu hi hs)

theorem tilted_mem (hs : s ∈ Icc 0 1) : tilted F s i ∈ Icc 0 s := by
  have h₀ := mass_pos h hp hu hi hs
  have h₁ := sub_pos.mpr (success_mem h hi).2
  exact ⟨div_nonneg (mul_nonneg hs.1 h₁.le) h₀.le,
    (div_le_iff₀ h₀).mpr (mul_le_mul_of_nonneg_left (mass_ge h hp hu hi hs) hs.1)⟩

theorem tilt_mono (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    tilted F s i ≤ tilted F t i := by
  have h₀ := sub_pos.mpr (success_mem h hi).2
  exact (div_le_div_of_nonneg_left (mul_nonneg hs h₀.le)
    (mass_pos h hp hu hi ⟨hs.trans hst,ht⟩)
    (sub_nonneg.mp (mass_step h hp hu hi hs ht hst).1)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst h₀.le)
      (mass_pos h hp hu hi ⟨hs.trans hst,ht⟩).le)

theorem tilt_left (hs : 0 ≤ s) (hsa : s ≤ F.a) :
    1-tilted F s i / F.z i ≤ (F.a-s)*(1/F.a+F.E.odds i) := by
  have ha := a_mem h
  have ha' := ha.1
  have h₀ := sub_pos.mpr (success_mem h hi).2
  have h₁ := mass_pos h hp hu hi ⟨hs,hsa.trans ha.2.le⟩
  have h₂ := mass_pos h hp hu hi (Ioo_subset_Icc_self ha)
  have hd := mass_step h hp hu hi hs ha.2.le hsa
  calc
    _ = (F.a-s)*(1/F.a) + s/F.a*((mass F i s-mass F i F.a)/mass F i s) := by
      rw [← tilt_at F]
      unfold tilted
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add le_rfl
      refine le_trans (mul_le_of_le_one_left (div_nonneg hd.1 h₁.le)
        ((div_le_one ha').mpr hsa)) ?_
      exact ((div_le_div_of_nonneg_left hd.1 h₀
        (mass_ge h hp hu hi ⟨hs,hsa.trans ha.2.le⟩)).trans
        (div_le_div_of_nonneg_right hd.2 h₀.le)).trans_eq (by unfold Normal.odds; ring)

omit hp in
theorem mass_chord (has : F.a ≤ s) (hs : s ≤ 1) :
    (1-s)*(mass F i F.a-F.a*(1-F.E.pᵢ i)) ≤
      (1-F.a)*(mass F i s-s*(1-F.E.pᵢ i)) := by
  have ha := a_mem h
  have hi₀ := pre_int h hu hi ha.1.le hs has
  have hi₁ := pre_int h hu hi (ha.1.le.trans has) le_rfl hs
  have h₀ := intervalIntegral.integral_mono_on has intervalIntegrable_const hi₀
    (fun x hx => pre_anti h hu hi ⟨ha.1.le.trans hx.1,hx.2.trans hs⟩
      ⟨ha.1.le.trans has,hs⟩ hx.2)
  have h₁ := intervalIntegral.integral_mono_on hs hi₁ intervalIntegrable_const
    (fun x hx => pre_anti h hu hi ⟨ha.1.le.trans has,hs⟩
      ⟨(ha.1.le.trans has).trans hx.1,hx.2⟩ hx.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₀ h₁
  unfold mass
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr has)]

theorem tilt_right (has : F.a ≤ s) (hs : s ≤ 1) :
    (tilted F s i-F.z i)/(1-F.z i) ≤ (s-F.a)/(1-F.a) := by
  have ha := a_mem h
  have h₀ := mass_pos h hp hu hi (Ioo_subset_Icc_self ha)
  have h₁ := mass_pos h hp hu hi ⟨ha.1.le.trans has,hs⟩
  have hz : F.z i < 1 := (tilted_mem h hp hu hi (Ioo_subset_Icc_self ha)).2.trans_lt ha.2
  have hh : (1-s)*(1-F.z i) ≤ (1-F.a)*(1-tilted F s i) := by
    rw [← tilt_at F]
    unfold tilted
    rw [sub_div' h₀.ne', sub_div' h₁.ne', one_mul, one_mul, ← mul_div_assoc, ← mul_div_assoc]
    refine le_trans (div_le_div_of_nonneg_right (mass_chord h hu hi has hs) h₀.le) ?_
    have hpos : 0 ≤ mass F i s-s*(1-F.E.pᵢ i) := sub_nonneg.mpr
      ((mul_le_of_le_one_left (sub_pos.mpr (success_mem h hi).2).le hs).trans
        (mass_ge h hp hu hi ⟨ha.1.le.trans has,hs⟩))
    exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ha.2.le) hpos) h₁
      (sub_nonneg.mp (mass_step h hp hu hi ha.1.le hs has).1)
  rw [div_le_div_iff₀ (sub_pos.mpr hz) (sub_pos.mpr ha.2)]
  linarith only [hh]

end
end Sharp.Fixed.Gain
