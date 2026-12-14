module

public import ProphetSecretary.Proofs.IID.Recursion
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {d : ℝ} {μ : Law}

theorem measurable_drop (d : ℝ) : Measurable (fun x => if d < x then x else (0:ℝ)) :=
  measurable_id.indicator measurableSet_Ioi

theorem offer_reduce (hd : 0 ≤ d) (hμ : Offer μ) : Offer (reduce d μ) := by
  let := hμ.1
  unfold reduce
  refine ⟨⟨by rw [Measure.map_apply (measurable_drop d) MeasurableSet.univ]; simp⟩, ?_, ?_⟩
  · rw [ae_map_iff (measurable_drop d).aemeasurable measurableSet_Ici]
    filter_upwards with x
    split_ifs with h
    · exact hd.trans h.le
    · exact le_rfl
  · rw [integrable_map_measure measurable_id.aestronglyMeasurable (measurable_drop d).aemeasurable]
    exact hμ.2.2.indicator measurableSet_Ioi

theorem support_reduce (d : ℝ) (μ : Law) : ∀ᵐ x ∂reduce d μ, x = 0 ∨ d < x := by
  unfold reduce
  rw [ae_map_iff (p:=fun x => x = 0 ∨ d < x) (measurable_drop d).aemeasurable
    ((measurableSet_singleton (0:ℝ)).union measurableSet_Ioi)]
  filter_upwards with x
  by_cases h : d < x <;> simp [h]

theorem mass_reduce (hd : 0 ≤ d) (μ : Law) : (reduce d μ) (Ioi d) = μ (Ioi d) := by
  unfold reduce
  rw [Measure.map_apply (measurable_drop d) measurableSet_Ioi]
  congr 1
  ext x
  by_cases h : d < x <;> simp [h, not_lt.mpr hd]

theorem reduce_step (hd : 0 ≤ d) (hμ : Offer μ) (z : ℝ) : step (reduce d μ) z ≤ step μ z := by
  have hr := step_integrable (offer_reduce hd hμ) z
  unfold step reduce
  rw [integral_map (measurable_drop d).aemeasurable hr.aestronglyMeasurable]
  apply integral_mono_ae (hr.comp_measurable (measurable_drop d)) (step_integrable hμ z)
  filter_upwards [hμ.2.1] with x hx
  apply max_le_max _ le_rfl
  dsimp
  split_ifs
  · exact le_rfl
  · exact hx

theorem reduce_online (hd : 0 ≤ d) (hμ : Offer μ) (n : ℕ) :
    V (reduce d μ) n ≤ V μ n ∧ U (reduce d μ) d n ≤ U μ d n := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have hv : V (reduce d μ) (k+1) ≤ V μ (k+1) :=
      (reduce_step hd hμ _).trans (step_mono hμ ih.1)
    refine ⟨hv, ?_⟩
    rw [U, U]
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left ((reduce_step hd hμ _).trans (step_mono hμ ih.2)) (by positivity))
      (max_le_max le_rfl hv)) (by positivity)

/- The coupling of preliminaries.tex:59–61, by applying the same deterministic
replacement to the next draw in both finite recursions. -/
theorem reduce_P (hd : 0 ≤ d) (hμ : Offer μ) (n : ℕ) (b : ℝ) (hb : d ≤ b) :
    P (reduce d μ) b n = P μ b n := by
  have hr := offer_reduce hd hμ
  induction n generalizing b with
  | zero => rw [P_zero _ hr, P_zero _ hμ]
  | succ k ih =>
    rw [P_succ _ _ hr, P_succ _ _ hμ]
    have hi : Integrable (fun y => P (reduce d μ) (max y b) k) (reduce d μ) := by
      let := hr.1
      have ht := top_integrable (X:=fun _ : Fin k => reduce d μ) (fun _ => hr) b
      have hi : Integrable (fun z : ℝ × (Fin k → ℝ) => max z.1 (top b z.2))
          ((reduce d μ).prod (Measure.pi fun _ : Fin k => reduce d μ)) :=
        (hr.2.2.comp_fst _).sup (ht.comp_snd _)
      simpa only [P, top_max] using hi.integral_prod_left
    refine (integral_map (μ:=μ) (measurable_drop d).aemeasurable hi.aestronglyMeasurable).trans ?_
    apply integral_congr_ae
    filter_upwards with y
    split_ifs with h
    · exact ih _ (le_max_of_le_right hb)
    · rw [max_eq_right (hd.trans hb), max_eq_right ((le_of_not_gt h).trans hb), ih _ hb]

theorem reduce_finite (n : ℕ) (hd : 0 ≤ d) (hμ : Offer μ) :
    prophet (anchored n d (reduce d μ)) = prophet (anchored n d μ) ∧
    secretary (anchored n d (reduce d μ)) ≤ secretary (anchored n d μ) := by
  rw [secretary_eq _ hd (offer_reduce hd hμ), secretary_eq _ hd hμ,
    prophet_eq _ hd (offer_reduce hd hμ), prophet_eq _ hd hμ]
  exact ⟨reduce_P hd hμ n d le_rfl, (reduce_online hd hμ n).2⟩


theorem P_no_success (hμ : Offer μ) (hp : μ (Ioi d) = 0) (n : ℕ) :
    P μ d n = d := by
  let := hμ.1
  have ha : ∀ᵐ x ∂μ, x ≤ d := by rw [ae_iff]; simp only [not_le]; exact hp
  induction n with
  | zero => exact P_zero _ hμ
  | succ k ih =>
    rw [P_succ _ _ hμ]
    have hi : (fun y => P μ (max y d) k) =ᵐ[μ] (fun _ => d) := by
      filter_upwards [ha] with y hy
      rw [max_eq_right hy, ih]
    rw [integral_congr_ae hi]
    simp

theorem U_ge (hμ : Offer μ) (d : ℝ) (n : ℕ) : d ≤ U μ d n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [U]
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left (ih.trans (le_step hμ _)) (show (0:ℝ) ≤ k+1 by positivity)
    linarith [le_max_left d (V μ (k+1))]

theorem constant_example (n : ℕ) (hn : 1 ≤ n) :
    prophet (anchored n 0 (Measure.dirac 1)) = 1 ∧
    secretary (anchored n 0 (Measure.dirac 1)) ≤ 1 := by
  have hμ := dirac_offer (show (0:ℝ) ≤ 1 by norm_num)
  rw [prophet_eq n le_rfl hμ, secretary_eq n le_rfl hμ]
  constructor
  · have hh : Measure.dirac (1:ℝ) (Ioi 1) = 0 := by simp
    cases n with
    | zero => contradiction
    | succ k =>
      rw [P_succ _ _ hμ, integral_dirac, max_eq_left zero_le_one, P_no_success hμ hh]
  · have hv (k : ℕ) : V (Measure.dirac 1) k ≤ 1 := by
      induction k with
      | zero => exact zero_le_one
      | succ k ih => rw [V, step, integral_dirac, max_eq_left ih]
    clear hn
    induction n with
    | zero => exact zero_le_one
    | succ k ih =>
      rw [U, step, integral_dirac, max_eq_left ih]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [max_le zero_le_one (hv (k+1))]

theorem cn_le_one (n : ℕ) (hn : 1 ≤ n) : cn n ≤ 1 := by
  obtain ⟨hp, hs⟩ := constant_example n hn
  have hμ := dirac_offer (show (0:ℝ) ≤ 1 by norm_num)
  rw [secretary_eq _ le_rfl hμ] at hs
  have h := (cn_le n le_rfl hμ (hp.symm ▸ zero_lt_one)).trans hs
  rwa [hp, mul_one] at h

theorem reduce_inf (n : ℕ) (hn : 1 ≤ n) : cn n = reducedFinite n := by
  obtain ⟨hp, hs⟩ := constant_example n hn
  have hμ := dirac_offer (show (0:ℝ) ≤ 1 by norm_num)
  let A := {z : ℝ | ∃ (d : ℝ) (μ : Law), 0 ≤ d ∧ Offer μ ∧
    (∀ᵐ x ∂μ, x = 0 ∨ d < x) ∧ 0 < μ (Ioi d) ∧ 0 < prophet (anchored n d μ) ∧
    z = secretary (anchored n d μ) / prophet (anchored n d μ)}
  have ex : secretary (anchored n 0 (Measure.dirac 1)) ∈ A :=
    ⟨0, Measure.dirac 1, le_rfl, hμ, by simp, by simp, by rw [hp]; norm_num, by rw [hp,div_one]⟩
  have hb : ∀ z ∈ A, cn n ≤ z := by
    rintro _ ⟨d,μ,hd,h,_,_,hp',rfl⟩
    rw [secretary_eq _ hd h]
    exact (le_div_iff₀ hp').mpr (cn_le n hd h hp')
  have hba : BddBelow A := ⟨cn n,hb⟩
  change cn n = sInf A
  refine le_antisymm (le_csInf ⟨_,ex⟩ hb) ?_
  unfold cn
  apply le_csInf
  · exact ⟨_,0,Measure.dirac 1,le_rfl,hμ,by rw [hp];norm_num,rfl⟩
  rintro _ ⟨d,μ,hd,h,hp',rfl⟩
  rcases eq_or_lt_of_le (bot_le : (0:ℝ≥0∞) ≤ μ (Ioi d)) with ht | ht
  · have he := (prophet_eq n hd h).trans (P_no_success h ht.symm n)
    refine (csInf_le hba ex).trans (hs.trans ?_)
    apply (le_div_iff₀ hp').mpr
    rw [one_mul, he, secretary_eq n hd h]
    exact U_ge h _ _
  · obtain ⟨he, hu⟩ := reduce_finite n hd h
    have hex : secretary (anchored n d (reduce d μ)) / prophet (anchored n d μ) ∈ A :=
      ⟨d,reduce d μ,hd,offer_reduce hd h,support_reduce _ _,by rwa [mass_reduce hd],
        by rwa [he],by rw [he]⟩
    exact (csInf_le hba hex).trans (div_le_div_of_nonneg_right hu hp'.le)

end Sharp.IID.Finite

