module

public import ProphetSecretary.Proofs.Games.Trial
import Mathlib.Tactic.Ring

/-! The contribution of a test clock after the first observation.
Rescale the remaining interval to (0,1] and remove the observed source. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next

variable {p f : Field} {S : State} {s : ℝ} {e : Event} {E : Set Event}

private theorem seen_later (ht : e.1 ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht' : 0 < t) :
    seen S (insert e (advance e.1 '' E)) (e.1+(1-e.1)*t) =
      seen (drop S (source e)) E t := by
  have ha := sub_pos.mpr ht.2
  have hb : e.1 < e.1 + (1-e.1)*t := lt_add_of_pos_right _ (mul_pos ha ht')
  ext i
  simp only [seen,drop,Finset.mem_filter]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨⟨hi,(h e (mem_insert _ _) hb).symm⟩,fun a haE hat => ?_⟩
    exact h (advance e.1 a) (Or.inr ⟨a,haE,rfl⟩)
      (add_lt_add_right (mul_lt_mul_of_pos_left hat ha) _)
  · rintro ⟨⟨hi,hne⟩,h⟩
    refine ⟨hi,?_⟩
    rintro a (rfl | ⟨a,haE,rfl⟩) hat
    · exact hne.symm
    · exact h a haE ((mul_lt_mul_iff_right₀ ha).mp (lt_of_add_lt_add_left hat))

private theorem alive_later (ht : e.1 ∈ Ioo (0:ℝ) 1) (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1)
    {t : ℝ} (ht' : 0 < t) :
    alive p S s (insert e (advance e.1 '' E)) (e.1+(1-e.1)*t) ↔
      amount e ≤ p (drop S (source e)) (s*(1-e.1)) ∧
      alive p (drop S (source e)) (s*(1-e.1)) E t := by
  have ha := sub_pos.mpr ht.2
  have hfirst : seen S (insert e (advance e.1 '' E)) e.1 = S := by
    ext i
    simp only [seen,Finset.mem_filter,and_iff_left_iff_imp]
    intro _
    rintro a (rfl | ⟨a,haE,rfl⟩) he
    · exact he.false.elim
    · exact (he.not_ge (le_add_of_nonneg_right (mul_pos ha (hE a haE).1).le)).elim
  have hclock (x : ℝ) : s*(1-(e.1+(1-e.1)*x)) = s*(1-e.1)*(1-x) := by ring
  constructor
  · intro h
    constructor
    · have h₀ := h e (mem_insert _ _) (lt_add_of_pos_right _ (mul_pos ha ht'))
      rwa [hfirst] at h₀
    · intro a haE hat
      have h₁ := h (advance e.1 a) (Or.inr ⟨a,haE,rfl⟩)
        (add_lt_add_right (mul_lt_mul_of_pos_left hat ha) _)
      simp only [advance,seen_later ht (hE a haE).1,hclock] at h₁
      exact h₁
  · rintro ⟨h₀,h₁⟩ a (rfl | ⟨a,haE,rfl⟩) hat
    · rw [hfirst]
      exact h₀
    · have hlt : a.1 < t := (mul_lt_mul_iff_right₀ ha).mp (lt_of_add_lt_add_left hat)
      simp only [advance,seen_later ht (hE a haE).1,hclock]
      exact h₁ a haE hlt

theorem late_insert (ht : e.1 ∈ Ioo (0:ℝ) 1) (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) :
    late p f S s (insert e (advance e.1 '' E)) =
      (1-e.1) * (if amount e ≤ p (drop S (source e)) (s*(1-e.1)) then
        test p f (drop S (source e)) (s*(1-e.1)) E else 0) := by
  have ha := sub_pos.mpr ht.2
  let F := insert e (advance e.1 '' E)
  have he (t : ℝ) : (∃ a ∈ F, a.1 < t) ↔ t ∈ Ioi e.1 := by
    constructor
    · rintro ⟨a,rfl | ⟨a,haE,rfl⟩,hat⟩
      · exact hat
      · exact lt_trans (lt_add_of_pos_right _ (mul_pos ha (hE a haE).1)) hat
    · exact fun h => ⟨e,mem_insert _ _,h⟩
  have emb : MeasurableEmbedding (fun t => e.1+(1-e.1)*t) := by
    refine Measurable.measurableEmbedding (by fun_prop) ?_
    exact fun _ _ h => mul_left_cancel₀ ha.ne' (add_left_cancel h)
  have hlate : late p f S s F = ∫ t in Ioi e.1, reward p f S s F t ∂uniform := by
    rw [← integral_indicator measurableSet_Ioi,late]
    simp only [he,indicator]
  rw [hlate,uniform_later (show e.1 ∈ Ico 0 1 from ⟨ht.1.le,ht.2⟩),
    integral_smul_measure,ENNReal.toReal_ofReal ha.le,smul_eq_mul,emb.integral_map]
  apply congrArg ((1-e.1) * ·)
  have hpos : ∀ᵐ t ∂uniform, 0 < t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ht.1
  by_cases h : amount e ≤ p (drop S (source e)) (s*(1-e.1))
  · rw [ite_eq_left h,test]
    apply integral_congr_ae
    filter_upwards [hpos] with t ht'
    have hclock : s*(1-(e.1+(1-e.1)*t)) = s*(1-e.1)*(1-t) := by ring
    simp only [F,reward,alive_later ht hE ht',h,true_and,seen_later ht ht',hclock]
  · rw [ite_eq_right h,← integral_zero ℝ ℝ (μ := uniform)]
    apply integral_congr_ae
    filter_upwards [hpos] with t ht'
    simp only [F,reward,alive_later ht hE ht',h,false_and,ite_false]

end Sharp.PS.Trial
