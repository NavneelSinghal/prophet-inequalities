module

public import ProphetSecretary.Proofs.Fixed.GainRight
public import ProphetSecretary.Proofs.Fixed.GainTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Conditional Jensen and the pointwise lower bounds on the gain
integrand, fix.tex:529–544. The two sides use separate integrals
meeting at α. Values at their shared endpoint do not affect either. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

def payoff (F : Reduction) (left : Bool) (s : ℝ) (B : Finset ℕ) :=
  if left then pos (b F s B-F.d) else pos (F.d-b F s B)

def edge (F : Reduction) (H : ℝ) (left : Bool) (s : ℝ) (A : Finset ℕ) :=
  if left then pos (b F F.a A-F.d-(F.a-s)*F.Lavg H)
  else pos (F.d-b F F.a A-(s-F.a)*F.Lavg H)

def info (F : Reduction) (S : Finset ℕ) (left : Bool) (s : ℝ) :=
  (∏ i ∈ S, mass F i s) * expect (tilted F s) S (payoff F left s)

/-- Equation fix:info, with the time integral split at the cutoff. -/
def Information (F : Reduction) (S : Finset ℕ) :=
  (∫ s in (0:ℝ)..F.a, info F S true s) + (∫ s in F.a..1, info F S false s) ≤ F.gain

variable {F : Reduction} {A S : Finset ℕ} {i : ℕ} {H s : ℝ} {p q : ℕ → ℝ}

theorem H_nonneg (h : F.base) (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) : 0 ≤ H := by
  by_contra! hneg
  have hempty : (finite h).toFinset = ∅ := by
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hneg.not_ge ((he i ((finite h).mem_toFinset.mp hi)).1.trans
        (he i ((finite h).mem_toFinset.mp hi)).2)
  have hq := q_prod h
  rw [hempty, Finset.prod_empty] at hq
  have hl := l_pos h
  simp [Reduction.l, Normal.rate, hq] at hl

theorem jensen {f : Finset ℕ → ℝ} (hp : ∀ i ∈ S, p i ∈ Icc 0 1) {x : ℝ}
    (hx : x ≤ expect p S f) : pos x ≤ expect p S (fun B => pos (f B)) := by
  apply max_le
  · exact hx.trans (expect_mono hp fun _ _ => le_max_left _ _)
  · exact (expect_const p S 0).ge.trans (expect_mono hp fun _ _ => le_max_right _ _)

section
variable (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
include h hp hu

theorem z_bounds (hi : i ∈ F.labels) : F.z i ∈ Ioo 0 1 := by
  have ha := a_mem h
  have ha' := Ioo_subset_Icc_self ha
  exact ⟨div_pos (mul_pos ha.1 (sub_pos.mpr (success_mem h hi).2)) (mass_pos h hp hu hi ha'),
    (tilted_mem h hp hu hi ha').2.trans_lt ha.2⟩

theorem z_all : ∀ i ∈ (finite h).toFinset, F.z i ∈ Icc 0 1 :=
  fun _ hi => Ioo_subset_Icc_self (z_bounds h hp hu ((finite h).mem_toFinset.mp hi))

theorem info_ge (hs : s ∈ Icc 0 1) (left : Bool) :
    F.E.q * expect (tilted F s) (finite h).toFinset (payoff F left s) ≤
    info F (finite h).toFinset left s := by
  apply mul_le_mul_of_nonneg_right
  · rw [q_prod h]
    exact Finset.prod_le_prod₀ (fun _ hi => (sub_pos.mpr (success_mem h
      ((finite h).mem_toFinset.mp hi)).2).le)
      (fun _ hi => mass_ge h hp hu ((finite h).mem_toFinset.mp hi) hs)
  · refine (expect_const _ _ 0).ge.trans (expect_mono ?_ ?_)
    · intro i hi
      have hh := tilted_mem h hp hu ((finite h).mem_toFinset.mp hi) hs
      exact ⟨hh.1,hh.2.trans hs.2⟩
    · intro B _
      unfold payoff
      split <;> exact le_max_right _ _

theorem point_left (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hs : s ∈ Icc 0 F.a) :
    F.E.q * expect F.z (finite h).toFinset (edge F H true s) ≤
    info F (finite h).toFinset true s := by
  let S := (finite h).toFinset
  let r := fun i => tilted F s i / F.z i
  have ha := a_mem h
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ha.2.le⟩
  have hm : ∀ i ∈ S, (1-F.z i)*0 + F.z i*r i = tilted F s i := by
    intro i hi
    have hz := z_bounds h hp hu ((finite h).mem_toFinset.mp hi)
    simp [r,mul_div_cancel₀ _ hz.1.ne']
  refine le_trans ?_ (info_ge h hp hu hs' true)
  apply mul_le_mul_of_nonneg_left _ (q_pos h).le
  rw [← coupling (fun _ => 0) r hm]
  apply expect_mono (z_all h hp hu)
  intro A hA
  have hA' : ↑A ⊆ F.labels := fun _ hi => (finite h).mem_toFinset.mp (hA hi)
  have hc : ∀ i ∈ S, condProb (fun _ => 0) r A i ∈ Icc 0 1 := by
    intro i hi
    have hi' := (finite h).mem_toFinset.mp hi
    have hz := z_bounds h hp hu hi'
    unfold condProb
    split
    · exact ⟨div_nonneg (tilted_mem h hp hu hi' hs').1 hz.1.le,
        (div_le_one hz.1).mpr (tilt_mono h hp hu hi' hs.1 ha.2.le hs.2)⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have hh := left_mean h hA' he (H_nonneg h he) hs.2 hc (fun i hi => by
    rw [condProb, ite_eq_left hi]
    exact tilt_left h hp hu (hA' hi) hs.1 hs.2)
  apply jensen (f := fun B => b F s B - F.d) hc
  rw [expect_sub, expect_const]
  linarith only [hh]

theorem point_right (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hs : s ∈ Icc F.a 1) :
    F.E.q * expect F.z (finite h).toFinset (edge F H false s) ≤
    info F (finite h).toFinset false s := by
  let S := (finite h).toFinset
  let r := fun i => (tilted F s i-F.z i)/(1-F.z i)
  have ha := a_mem h
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ha.1.le.trans hs.1,hs.2⟩
  have hm : ∀ i ∈ S, (1-F.z i)*r i + F.z i*1 = tilted F s i := by
    intro i hi
    have hz := sub_pos.mpr (z_bounds h hp hu ((finite h).mem_toFinset.mp hi)).2
    unfold r
    rw [mul_div_cancel₀ _ hz.ne', mul_one, sub_add_cancel]
  refine le_trans ?_ (info_ge h hp hu hs' false)
  apply mul_le_mul_of_nonneg_left _ (q_pos h).le
  rw [← coupling r (fun _ => 1) hm]
  apply expect_mono (z_all h hp hu)
  intro A hA
  have hA' : ↑A ⊆ F.labels := fun _ hi => (finite h).mem_toFinset.mp (hA hi)
  have hc : ∀ i ∈ S, condProb r (fun _ => 1) A i ∈ Icc 0 1 := by
    intro i hi
    have hi' := (finite h).mem_toFinset.mp hi
    have hz := sub_pos.mpr (z_bounds h hp hu hi').2
    unfold condProb
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨div_nonneg (sub_nonneg.mpr (tilt_mono h hp hu hi' ha.1.le hs.2 hs.1)) hz.le,
        (div_le_one hz).mpr (sub_le_sub_right ((tilted_mem h hp hu hi' hs').2.trans hs.2) _)⟩
  have hh := right_mean h hA' he hs.1 hc (fun i hi hni => by
    rw [condProb, ite_eq_right hni]
    exact tilt_right h hp hu ((finite h).mem_toFinset.mp hi) hs.1 hs.2)
  apply jensen (f := fun B => F.d - b F s B) hc
  rw [expect_sub, expect_const]
  linarith only [hh]

end
end Sharp.Fixed.Gain
