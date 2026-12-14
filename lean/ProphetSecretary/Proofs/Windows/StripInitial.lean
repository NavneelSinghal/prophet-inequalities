module

public import ProphetSecretary.Proofs.Windows.StripChordProfile
public import ProphetSecretary.Proofs.Windows.StripExactNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initial upper profile before the first improvement. The survival
at the last time is one, and reciprocal concavity bounds all intervening
values by the chord through the endpoints. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Exact
open Profile

variable {m : ℕ} {a : System m}

theorem profile_anti (ha : a.base) : AntitoneOn a.F unit := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_left ha.2.2.1.1.le (Spos ha (time_nonneg ha hx))
    (S_mono ha (time_nonneg ha hx) (time_nonneg ha hy) (time_mono ha hx hy hxy))

theorem profile_end (ha : a.base) : a.F 1 = a.g := by
  have h : Length.Bounded a (a.time 1) :=
    ⟨(regular ha).bound.meas, fun i u => ⟨((regular ha).bound.bound i u).1, duration_le ha i u⟩⟩
  have ht : a.S (a.time 1) = 1 := Finset.prod_eq_one fun i _ => h.B_end i
  rw [System.F,ht,div_one]

theorem initial_bound (ha : a.base) {y : ℝ} (hy : y ∈ unit) :
    a.F y ≤ a.g/(1-a.g*(1-y)) := by
  have hg := ha.2.2.1
  have hf := StripChord.F_pos ha hy
  have he := (StripChord.reciprocal_concave ha).2
    (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩)
    (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,profile_end ha] at he
  have h₀ : 1/a.F 0 = (1-a.g)/a.g := by
    rw [System.F,time_zero ha,ha.2.2.2.2,one_div,inv_div]
  rw [h₀,← mul_div_assoc,← mul_div_assoc,← add_div,
    show (1-y)*(1-a.g)+y*1 = 1-a.g*(1-y) by ring] at he
  have hp := sub_pos.mpr ((mul_le_of_le_one_right hg.1.le (sub_le_self 1 hy.1)).trans_lt hg.2)
  rw [div_le_div_iff₀ hg.1 hf,one_mul,mul_comm] at he
  exact (le_div_iff₀ hp).mpr he

end Sharp.Windows.Strip.Exact
