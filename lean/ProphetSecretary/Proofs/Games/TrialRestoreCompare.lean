module

import all ProphetSecretary.Proofs.Games.TrialODE

public import ProphetSecretary.Proofs.Games.TrialRestoreRate
public import ProphetSecretary.Proofs.Games.TrialSurvival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Restore
open Trial Flow
open scoped Classical
variable {p d e f : Trial.Field} {k l : ℝ}
variable {G R F : Game} {σ : ℕ → Law} {B z s : ℝ} {S A : State}

/-! Add the expected gains of the restored sources to the shifted
old value minus the restored value. For a label, its arrival has yet
to occur and its clock is uniform on the remaining interval. This is
why its trial integral is divided by the remaining length in label.
The only uncancelled payment is the smooth approximation to the old
expiry bonus. -/

def total (R F : Game) (σ : ℕ → Law) (A : State) (z : ℝ) (n : ℕ) :=
  diffV R F z n + value R (price R 0) (reward F σ 0) +
    ∑ i ∈ A, label R i (reward F σ (i+1))

theorem source_sub (hs : s ∈ Ioc 0 1) (hf : Continuous (f S)) (hg : Continuous (p S)) :
    sourceTerm R (f-p) S s = sourceTerm R f S s - sourceTerm R p S s := by
  have hi := Trial.weighted_int R (S:=S) (f:=f) hs hf.continuousOn
  have hj := Trial.weighted_int R (S:=S) (f:=p) hs hg.continuousOn
  simp only [sourceTerm,Pi.sub_apply]
  rw [← mul_sub,← integral_sub hi hj]
  simp only [mul_sub]

theorem total_step (h : Data G R F σ B z) (n : ℕ) (hA : ↑A ⊆ F.active)
    (hS : S ⊆ A) (hs : s ∈ Ioc 0 1) :
    Bound R (price R 0) (total R F σ A z n) S s (sourceTerm R (cash z n) S s) := by
  have hf : ↑S ⊆ F.active := fun _ hi => hA (hS hi)
  have hr : ↑S ⊆ R.active := by rw [← h.same];exact hf
  have hj : 0 ∈ F.indices := mem_insert _ _
  have hi (i : ℕ) (hi : i ∈ A) : i+1 ∈ F.indices := Or.inr ⟨i,hA hi,rfl⟩
  have hc : Continuous (cash z n S) := by unfold cash; fun_prop
  have hp := fun S => (continuous_price h.shifted 0 S).measurable
  let g := fun i => reward F σ (i+1)
  have hh : Bound R (price R 0) (diffV R F z n) S s
      (sourceTerm R (cash z n - reward F σ 0) S s - ∑ i ∈ S, due R i (g i) S s) :=
    rate_bound h.shifted hr hs hp (hc.sub (reward_cont h hj S)).continuousOn
      (fun i him => (reward_cont h (hi i (hS him)) _).continuousOn)
      (diffV_cont h n) (fun he => by rw [he];exact diffV_zero h n)
      (fun _ ht => diffV_deriv h n hf ht) (fun _ ht => rate_total h n hf ht)
  have hv := step_eq h.shifted hr hs hp (fun T => (reward_cont h hj T).measurable)
    (reward_bound h hj)
  have hh0 : Bound R (price R 0) (value R (price R 0) (reward F σ 0)) S s
      (sourceTerm R (reward F σ 0) S s) :=
    ⟨hv.1,(hv.2.2.trans (step_zero _ _ _ _ _ _)).le⟩
  have hh1 := Bound.sum (R:=R) (p:=price R 0) (S:=S) (s:=s)
    A (fun i => label R i (g i)) (fun i => due R i (g i) S s)
    (fun i him => label_bound h.shifted hr hs
      (fun T => (reward_cont h (hi i him) T).measurable) (reward_bound h (hi i him)))
  have he : (∑ i ∈ S, due R i (g i) S s) = ∑ i ∈ A, due R i (g i) S s :=
    Finset.sum_subset hS fun i _ hin => by simp [due,hin]
  have hw := (hh.add hh0).add hh1
  rw [source_sub hs hc (reward_cont h hj _),he,
    show ∀ a b c : ℝ, a-b-c+b+c = a by intros; ring] at hw
  exact hw

def size (R F : Game) (σ : ℕ → Law) (B z : ℝ) (A : State) :=
  ((B+R.J)+z+(B+F.J)) + (∫ x, |x| ∂σ 0) + ∑ i ∈ A, ∫ x, |x| ∂σ (i+1)

theorem total_bound (h : Data G R F σ B z) (n : ℕ) (hA : ↑A ⊆ F.active)
    (hS : S ⊆ A) (hs : s ∈ Ioc 0 1) :
    |total R F σ A z n S s| ≤ size R F σ B z A := by
  have hf : ↑S ⊆ F.active := fun _ hi => hA (hS hi)
  have hr : ↑S ⊆ R.active := by rw [← h.same];exact hf
  have hj : 0 ∈ F.indices := mem_insert _ _
  have hp := fun S => (continuous_price h.shifted 0 S).measurable
  have hv := step_eq h.shifted hr hs hp (fun T => (reward_cont h hj T).measurable)
    (reward_bound h hj)
  simp only [total,size,Pi.add_apply,Finset.sum_apply]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hv.2.1))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)))
  · have hb := bonus_mem h.pos n (Ioc_subset_Icc_self hs)
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (v_bound h.shifted _ hs)
        ((abs_of_nonneg hb.1).trans_le hb.2))) (v_bound h.full _ hs))
  intro i hi
  exact label_le h.shifted hs (integral_nonneg (fun _ => abs_nonneg _))
    (reward_bound h (show i+1 ∈ F.indices from Or.inr ⟨i,hA hi,rfl⟩))

theorem compare_total (h : Data G R F σ B z) (n : ℕ) (hA : ↑A ⊆ F.active) :
    total R F σ A z n A 1 ≤ value R (price R 0) (cash z n) A 1 := by
  let K := max (size R F σ B z A) (z*((n:ℝ)+1))
  have hr : ↑A ⊆ R.active := by rw [← h.same];exact hA
  refine Trial.compare (K:=K) (p:=price R 0) (f:=cash z n) h.shifted hr ?_ ?_ 1
    ⟨zero_lt_one,le_rfl⟩
  · intro S hS s hs
    have hh := total_step h n hA hS hs
    exact ⟨hh.1,(total_bound h n hA hS hs).trans (le_max_left _ _),
      hh.2.trans_eq (step_zero _ _ _ _ _ _).symm⟩
  intro S hS s hs
  have hk (T : State) (t : ℝ) (ht : t ∈ Icc 0 1) : |cash z n T t| ≤ z*((n:ℝ)+1) := by
    have hz := h.pos
    have h0 := sub_nonneg.mpr ht.2
    rw [cash,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 (sub_le_self 1 ht.1))
  have hv := step_eq h.shifted (S:=S) (fun _ hi => hr (hS hi)) hs
    (fun T => (continuous_price h.shifted 0 T).measurable)
    (fun T => by unfold cash; fun_prop) hk
  exact ⟨hv.1,hv.2.1.trans (le_max_right _ _),hv.2.2.ge⟩

end Sharp.PS.Restore
