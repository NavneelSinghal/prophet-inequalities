module

public import ProphetSecretary.Proofs.Prices.EarlyRate
import Mathlib.Tactic.Linarith

/-! Integrate the conditional comparison with the same decision threshold
for all proposals. This is the finite restriction of ran.tex 1035–1067. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS PS.Flow
variable {G : Game} {B b s p q : ℝ} {S : State} {f : ℝ → ℝ → ℝ}

theorem proposal_cont {μ : Law} [IsFiniteMeasure μ] (hi : Integrable id μ) (b p q : ℝ) :
    Continuous (proposal μ b p q) :=
  continuous_const.add (continuous_const.mul
    (continuous_const.sub ((gain_cont μ hi).add continuous_id)))

theorem continuation_mem (hg : regular G B) (hJ : G.J = 1) (S : Set ℕ)
    (hs : s ∈ Icc (0:ℝ) 1) : G.v S s ∈ Icc 0 (B+1) := by
  have hh := bounded_subset hg.1 S hs
  have ht := wait_le_V hh
  have hu := V_upper hh
  rw [show (G.subset S s).bonus = 0 from hg.2.1,add_zero] at ht
  rw [show (G.subset S s).bonus = 0 from hg.2.1,abs_zero,add_zero,
    show (G.subset S s).J = s by simp [Game.subset,hJ]] at hu
  exact ⟨hh.2.1.trans ht,hu.trans (add_le_add le_rfl hs.2)⟩

private theorem field_bdd {d : Trial.Field}
    (hd : ∀ S, ContinuousOn (d S) (Icc 0 1)) (A : State) :
    ∃ C : ℝ, ∀ S ⊆ A, ∀ s ∈ Icc (0:ℝ) 1, |d S s| ≤ C := by
  choose k hk using fun S => isCompact_Icc.exists_bound_of_continuousOn (hd S)
  obtain ⟨C,hC⟩ := (A.powerset.finite_toSet.image k).bddAbove
  exact ⟨C,fun S hS s hs => by
    rw [← norm_eq_abs]
    exact (hk S s hs).trans (hC ⟨S,Finset.mem_powerset.mpr hS,rfl⟩)⟩

theorem finite (hg : regular G B) (hJ : G.J = 1) (hi : 0 ∈ G.active)
    (hfin : G.active.Finite) (hf : Smooth f)
    (hl : Covers f b (∫ y, y ∂G.law 0) p q) :
    p + q*(b+1/2-G.V) - cost G f ≤
      Trial.pay G G G 1 (proposal (G.law 0) b p q) := by
  have ha : (G.without 1).active.Finite := hfin.subset (fun _ hx => hx.1)
  let A := ha.toFinset
  have hA : (A : Set ℕ) = (G.without 1).active := ha.coe_toFinset
  have hs : (A : Set ℕ) ⊆ G.active := fun _ h => (hA.subset h).1
  have ho := (hg.1.2.2.1 _ hi).1
  have := ho.1
  have hc := proposal_cont ho.2.2 b p q
  have ht : (Trial.plus 1 A : Set ℕ) = G.active := by
    refine Subset.antisymm (Trial.plus_subset (Or.inr ⟨0,hi,rfl⟩) hA.subset) ?_
    intro i hi'
    by_cases he : i = 0
    · simp [Trial.plus,he]
    exact Finset.mem_insert_of_mem (show i ∈ (A : Set ℕ) by
      rw [hA]
      exact ⟨hi',fun hh => he (Nat.succ.inj hh)⟩)
  have he : debt G f b p q A 1 = p + q*(b+1/2-G.V) - cost G f := by
    have hu : continuation G (Trial.plus 1 A) 1 = G.V := by
      simp [continuation,Game.v,Game.subset,ht]
    rw [debt,ite_eq_left hs,hu,count_eq hg hf hA,miss]
    ring
  have hp := fun S => (Trial.continuous_price hg 1 S).measurable
  have hr := Trial.continuous_fee hg hc
  have hd := debt_cont hg hf b p q
  obtain ⟨C,hC⟩ := field_bdd hd A
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 (B+1)))
  rw [← he,← Trial.value_eq_pay hg hg hg rfl rfl hA hc]
  refine Trial.compare (K := max C K) (p := Trial.price G 1)
    (f := Trial.fee G (proposal (G.law 0) b p q)) hg hs ?_ ?_ 1 ⟨zero_lt_one,le_rfl⟩
  · intro S hS s hst
    have hsub : (S : Set ℕ) ⊆ (G.without 1).active := by rw [← hA]; exact hS
    have hz : debt G f b p q S 0 = 0 := by simp [debt,count_zero]
    have hl' := Trial.step_bound hg (S := S) (fun _ h => hs (hS h)) hst hp
      (fun T => (hr T).continuousOn) hd hz (fun _ h => debt_deriv hg hf hi hsub h)
      (fun _ h => debt_rate hg hJ hi hf hl hsub h)
    exact ⟨hl'.1,(hC S hS s (Ioc_subset_Icc_self hst)).trans (le_max_left _ _),hl'.2⟩
  · intro S hS s hst
    have hh (T : State) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        |Trial.fee G (proposal (G.law 0) b p q) T t| ≤ K := by
      rw [Trial.fee_at _ _ _ ht,← norm_eq_abs]
      exact hK _ (continuation_mem hg hJ T ht)
    have hv := Trial.step_eq hg (S := S) (fun _ h => hs (hS h)) hst hp
      (fun T => (hr T).measurable) hh
    exact ⟨hv.1,hv.2.1.trans (le_max_right _ _),hv.2.2.ge⟩

end Sharp.Prices.Early
