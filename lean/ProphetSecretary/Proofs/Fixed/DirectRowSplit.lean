module

public import ProphetSecretary.Proofs.Fixed.DirectRowData
import all ProphetSecretary.Proofs.Fixed.RaisedCheckLoss
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss
variable {l L a A r b k x y q G s : ℝ} {f g : Fn} {c : Cells}

namespace Band
open RaisedCheck
variable {d : Band} {m : Cell} {j : Bracket}


attribute [local instance] uniform_prob
variable {β : ℝ}

/-! Split the clock square as in fix-num.tex 91–117. The pending
indicator integrates to s, the spent indicator to 1-max(β,s). -/
def spentPart (β : ℝ) (g : ℝ → ℝ → ℝ) (w : Pair) :=
  ind (max β (1-w.2) < w.1) * g w.1 (1-w.2)

theorem separate {F : Term} {g : ℝ → ℝ → ℝ}
    (hl : 0 < l) (ha : 0 < a) (β : ℝ) (hF : Continuous F)
    (hf : ContinuousOn f unit)
    (hp : ∀ z t, z < 1-t → F ((z,t),(affine l a).U (1-t)) = f (1-t))
    (hs : ∀ z t, F ((z,t),(affine l a).v (1-t)) = g z (1-t)) :
    Integrable (spentPart β g) timeLaw ∧
    (∫ w, eval (plan l a β) F w ∂timeLaw) =
      (∫ s in (0:ℝ)..1, s * f s) + ∫ w, spentPart β g w ∂timeLaw := by
  have hh : Integrable f uniform := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi := RaisedCheck.eval_int (p:=plan l a β) (Linear.U_cont hl ha)
    (fun s _ => (Linear.v_deriv hl a s).continuousAt.continuousWithinAt) hF
  have he : eval (plan l a β) F =ᵐ[timeLaw] fun w => upper f w + spentPart β g w := by
    filter_upwards [off_diagonal,show ∀ᵐ w ∂timeLaw, w.2 ∈ unit from by
      unfold timeLaw uniform
      rw [Measure.prod_restrict]
      exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
        fun _ hw => Ioc_subset_Icc_self hw.2] with w hw ht
    rcases w with ⟨z,t⟩
    change z ≠ 1-t at hw
    change t ∈ unit at ht
    simp only [eval,live,upper,spentPart,Schedule.W,Schedule.stop,plan]
    rcases lt_or_gt_of_ne hw with h|h
    · have h₁ : t < 1-z := by linarith
      have h₂ : ¬max β (1-t) < z := not_lt.mpr (h.le.trans (le_max_right _ _))
      rw [ite_eq_left h₁,hp z t h]
      by_cases he : z ≤ β <;> simp [ind,h₁.le,h,h₂,ht.2,he]
    · have h₁ : 1-z < t := by linarith
      rw [ite_eq_right h₁.not_gt,hs]
      by_cases he : z ≤ β
      · simp [ind,he,h₁.not_ge,h.not_gt,max_lt_iff,not_lt.mpr he]
      · simp [ind,he,h.not_gt,max_lt_iff,lt_of_not_ge he,h,ht.2]
  have hj : Integrable (spentPart β g) timeLaw := by
    refine (hi.sub (upper_int hh)).congr ?_
    filter_upwards [he] with w hw
    simp only [Pi.sub_apply,hw,add_sub_cancel_left]
  refine ⟨hj,?_⟩
  rw [integral_congr_ae he,integral_add (upper_int hh) hj,upper_mean hh,
    intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem profile_eq (hl : 0 < l) (ha : 0 < a) (hβ : β ∈ unit) :
    profile l a β x = (∫ s in (0:ℝ)..1, s * pos (x-(affine l a).U s)) +
      ∫ s in (0:ℝ)..1, (1-max β s) * pos (x-(affine l a).v s) := by
  obtain ⟨hi,he⟩ := separate (F:=fun u => pos (x-u.2))
    (f:=fun s => pos (x-(affine l a).U s)) (g:=fun _ s => pos (x-(affine l a).v s))
    hl ha β (by unfold pos; fun_prop)
    ((continuousOn_const.sub (Linear.U_cont hl ha)).sup continuousOn_const)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
  unfold profile
  rw [he,integral_prod_symm _ hi]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one]
  change _ = ∫ s, (1-max β s) * pos (x-(affine l a).v s) ∂uniform
  rw [← flip_mean (fun s => (1-max β s) * pos (x-(affine l a).v s))]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with t ht
  simp only [spentPart,integral_mul_const]
  have hh : max β (1-t) ∈ unit := ⟨hβ.1.trans (le_max_left _ _),
    max_le hβ.2 (sub_le_self _ ht.1)⟩
  rw [int_ind _ (p:=fun z => max β (1-t) < z) measurableSet_Ioi]
  change uniform.real (Ioi (max β (1-t))) * _ = _
  rw [uniform,measureReal_restrict_apply measurableSet_Ioi,inter_comm,
    Ioc_inter_Ioi, max_eq_right hh.1,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hh.2)]

end Band
end Sharp.Fixed.DirectCheck
