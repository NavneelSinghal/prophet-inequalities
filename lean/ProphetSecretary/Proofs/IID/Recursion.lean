module

public import ProphetSecretary.Proofs.Finite
public import ProphetSecretary.Companion
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

def step (μ : Law) (z : ℝ) := ∫ x, max x z ∂μ

def V (μ : Law) : ℕ → ℝ
  | 0 => 0
  | n+1 => step μ (V μ n)

def U (μ : Law) (d : ℝ) : ℕ → ℝ
  | 0 => d
  | n+1 => (((n:ℝ)+1) * step μ (U μ d n) + max d (V μ (n+1))) / ((n:ℝ)+2)

variable {n : ℕ} {d : ℝ} {μ : Law}

theorem head (n : ℕ) (d : ℝ) (μ : Law) : anchored n d μ 0 = Measure.dirac d := rfl
theorem tail (n : ℕ) (d : ℝ) (μ : Law) (i : Fin n) : anchored n d μ i.succ = μ :=
  Fin.cases_succ i

theorem anchored_offers (hd : 0 ≤ d) (hμ : Offer μ) (i : Fin (n+1)) :
    Offer (anchored n d μ i) := by
  cases i using Fin.cases with
  | zero =>
    rw [head]
    exact ⟨inferInstance, by simpa using hd, integrable_dirac (by simp)⟩
  | succ i => rwa [tail]

theorem bellman_pair (n : ℕ) (hd : 0 ≤ d) (μ : Law) (S : Finset (Fin (n+1)))
    (hs : 0 ∉ S) :
    bellman (anchored n d μ) S = V μ S.card ∧
    bellman (anchored n d μ) (insert 0 S) = U μ d S.card := by
  induction S using Finset.strongInductionOn
  case _ S ih =>
    have aux (i : Fin (n+1)) (hi : i ∈ S) :=
      ih (S.erase i) (Finset.erase_ssubset hi) (fun h => hs (Finset.mem_of_mem_erase h))
    have ht (i : Fin (n+1)) (hi : i ∈ S) : anchored n d μ i = μ := by
      cases i using Fin.cases with
      | zero => exact (hs hi).elim
      | succ i => exact tail _ _ _ _
    have hv : bellman (anchored n d μ) S = V μ S.card := by
      rw [bellman.eq_1, Finset.sum_coe_sort _ (fun i => ∫ y, max y (bellman (anchored n d μ) (S.erase i)) ∂anchored n d μ i), Finset.sum_congr (rfl : S = S)
        (g := fun _ => step μ (V μ (S.card-1))) (by
          intro i hi
          rw [ht i hi, (aux i hi).1, Finset.card_erase_of_mem hi]
          rfl)]
      rw [Finset.sum_const, nsmul_eq_mul]
      cases S.card with
      | zero => simp [V]
      | succ k => simp only [Nat.succ_sub_one, V]; field_simp
    refine ⟨hv, ?_⟩
    rw [bellman.eq_1, Finset.sum_coe_sort _ (fun i => ∫ y, max y (bellman (anchored n d μ) ((insert 0 S).erase i)) ∂anchored n d μ i), Finset.sum_insert hs, Finset.erase_insert hs, hv,
      head, integral_dirac, Finset.card_insert_of_notMem hs]
    rw [Finset.sum_congr (rfl : S = S) (g := fun _ => step μ (U μ d (S.card-1))) (by
      intro i hi
      have hi0 : (0 : Fin (n+1)) ≠ i := fun e => hs (e.symm ▸ hi)
      rw [ht i hi, Finset.erase_insert_of_ne hi0, (aux i hi).2, Finset.card_erase_of_mem hi]
      rfl)]
    rw [Finset.sum_const, nsmul_eq_mul]
    cases S.card with
    | zero => simp [V, U, max_eq_left hd]
    | succ k =>
      simp only [Nat.succ_sub_one, U, Nat.cast_succ]
      rw [add_comm (max _ _), add_assoc (k:ℝ), one_add_one_eq_two]

theorem secretary_eq (n : ℕ) (hd : 0 ≤ d) (hμ : Offer μ) :
    secretary (anchored n d μ) = U μ d n := by
  rw [PS.bellman_value _ _ (anchored_offers hd hμ)]
  simpa using (bellman_pair n hd μ (Finset.univ.erase 0) (by simp)).2

theorem step_nonneg (μ : Law) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ step μ z :=
  integral_nonneg fun _ => le_max_of_le_right hz

theorem U_nonneg (n : ℕ) (hd : 0 ≤ d) (μ : Law) : 0 ≤ U μ d n := by
  induction n with
  | zero => exact hd
  | succ k ih =>
    rw [U]
    exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (step_nonneg μ ih))
      (le_max_of_le_left hd)) (by positivity)

theorem cn_le (n : ℕ) (hd : 0 ≤ d) (hμ : Offer μ)
    (hp : 0 < prophet (anchored n d μ)) : cn n * prophet (anchored n d μ) ≤ U μ d n := by
  apply (le_div_iff₀ hp).mp
  unfold cn
  refine csInf_le ⟨0, ?_⟩ ⟨d,μ,hd,hμ,hp, ?_⟩
  · rintro _ ⟨b,ν,hb,hν,hp',rfl⟩
    rw [secretary_eq _ hb hν]
    exact div_nonneg (U_nonneg _ hb _) hp'.le
  · rw [secretary_eq _ hd hμ]


/-- The expected maximum with a deterministic lower bound b. -/
def top (b : ℝ) (x : Fin n → ℝ) := sSup (insert b (range x))
def P (μ : Law) (b : ℝ) (n : ℕ) := ∫ x, top b x ∂Measure.pi (fun _ : Fin n => μ)

theorem top_zero (b : ℝ) (x : Fin 0 → ℝ) : top b x = b := by simp [top]

theorem top_succ (b : ℝ) (x : Fin (n+1) → ℝ) :
    top b x = max (x 0) (top b (fun j => x j.succ)) := by
  have he : range x = insert (x 0) (range fun j : Fin n => x j.succ) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  unfold top
  rw [he, insert_comm, csSup_insert]
  · exact ((finite_range _).insert _).bddAbove
  · exact insert_nonempty _ _

theorem top_max (b y : ℝ) (x : Fin n → ℝ) : max y (top b x) = top (max y b) x := by
  induction n with
  | zero => simp [top_zero]
  | succ k ih => rw [top_succ, top_succ, max_left_comm, ih]

theorem top_integrable {X : Family n} (h : ∀ i, Offer (X i)) (b : ℝ) :
    Integrable (top (n:=n) b) (Measure.pi X) := by
  let : ∀ i, IsProbabilityMeasure (X i) := fun i => (h i).1
  induction n with
  | zero =>
    simp_rw [show top (n:=0) b = (fun _ => b) from funext (top_zero b)]
    exact integrable_const _
  | succ k ih =>
    let Y : Family k := fun i => X i.succ
    have hp := measurePreserving_piFinSuccAbove X 0
    rw [Fin.succAbove_zero] at hp
    have hi := ih (X:=Y) (fun i => h i.succ)
    have ht : Integrable (fun z : ℝ × (Fin k → ℝ) => max z.1 (top b z.2))
        ((X 0).prod (Measure.pi Y)) :=
      ((h 0).2.2.comp_fst _).sup (hi.comp_snd _)
    rw [show top (n:=k+1) b = (fun z : ℝ × (Fin k → ℝ) => max z.1 (top b z.2)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (k+1))) from funext (top_succ b)]
    exact (hp.integrable_comp ht.aestronglyMeasurable).mpr ht

theorem top_integral {X : Family (n+1)} (h : ∀ i, Offer (X i)) (b : ℝ) :
    (∫ x, top b x ∂Measure.pi X) =
    ∫ y, ∫ x, top (max y b) x ∂Measure.pi (fun i : Fin n => X i.succ) ∂X 0 := by
  let : ∀ i, IsProbabilityMeasure (X i) := fun i => (h i).1
  have hp := measurePreserving_piFinSuccAbove X 0
  rw [Fin.succAbove_zero] at hp
  have hi := top_integrable (X:=fun i : Fin n => X i.succ) (fun i => h i.succ) b
  let f := fun z : ℝ × (Fin n → ℝ) => max z.1 (top b z.2)
  have ht : Integrable f ((X 0).prod (Measure.pi fun i : Fin n => X i.succ)) :=
    ((h 0).2.2.comp_fst _).sup (hi.comp_snd _)
  rw [show top (n:=n+1) b = f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ)
      (0 : Fin (n+1))) from funext (top_succ b)]
  simp only [Function.comp_apply]
  rw [hp.integral_comp' f, integral_prod f ht]
  simp only [f, top_max]

theorem prophet_eq (n : ℕ) (hd : 0 ≤ d) (hμ : Offer μ) :
    prophet (anchored n d μ) = P μ d n := by
  unfold prophet
  rw [show (fun x : Fin (n+1) → ℝ => sSup (insert 0 (range x))) = top 0 from rfl,
    top_integral (anchored_offers hd hμ), head, integral_dirac, max_eq_left hd]
  simp only [tail, P]

theorem P_zero (b : ℝ) (hμ : Offer μ) : P μ b 0 = b := by
  let := hμ.1
  simp [P, top_zero]

theorem P_succ (n : ℕ) (b : ℝ) (hμ : Offer μ) :
    P μ b (n+1) = ∫ y, P μ (max y b) n ∂μ :=
  top_integral (X:=fun _ => μ) (fun _ => hμ) b

theorem P_one (b : ℝ) (hμ : Offer μ) : P μ b 1 = step μ b := by
  rw [P_succ _ _ hμ]
  simp only [P_zero _ hμ, step]


theorem step_integrable (hμ : Offer μ) (b : ℝ) : Integrable (fun x => max x b) μ := by
  let := hμ.1
  exact hμ.2.2.sup (integrable_const b)

theorem step_mono (hμ : Offer μ) : Monotone (step μ) :=
  fun _ _ h => integral_mono (step_integrable hμ _) (step_integrable hμ _)
    (fun _ => max_le_max le_rfl h)

theorem le_step (hμ : Offer μ) (b : ℝ) : b ≤ step μ b := by
  let := hμ.1
  have hh := integral_mono (integrable_const b) (step_integrable hμ b)
    (fun x => le_max_right x b)
  simpa [step] using hh

theorem step_add (hμ : Offer μ) (hd : 0 ≤ d) : step μ d ≤ step μ 0 + d := by
  let := hμ.1
  have h := integral_mono (step_integrable hμ d)
    ((step_integrable hμ 0).add (integrable_const d))
    (fun x => max_le (le_add_of_le_of_nonneg (le_max_left _ _) hd)
      (le_add_of_nonneg_left (le_max_right x 0)))
  simp only [Pi.add_apply] at h
  rw [integral_add (step_integrable hμ 0) (integrable_const d)] at h
  simpa [step] using h

theorem dirac_offer (hd : 0 ≤ d) : Offer (Measure.dirac d) :=
  ⟨inferInstance, by simpa using hd, integrable_dirac (by simp)⟩

theorem P_ge (hμ : Offer μ) (b : ℝ) (n : ℕ) : b ≤ P μ b n := by
  let := hμ.1
  have h := integral_mono (μ:=Measure.pi fun _ : Fin n => μ) (integrable_const b)
    (top_integrable (fun _ => hμ) b)
    (fun x => le_csSup (((finite_range x).insert b).bddAbove) (mem_insert _ _))
  simpa [P, top] using h

theorem lower_cn (n : ℕ) (r : ℝ)
    (h : ∀ d ≥ 0, ∀ μ, Offer μ → r * P μ d n ≤ U μ d n) : r ≤ cn n := by
  unfold cn
  apply le_csInf
  · have hδ := dirac_offer (show (0:ℝ) ≤ 1 by norm_num)
    refine ⟨_,1,Measure.dirac 1,by norm_num,hδ,?_,rfl⟩
    rw [prophet_eq _ (by norm_num) hδ]
    exact lt_of_lt_of_le zero_lt_one (P_ge hδ _ _)
  · rintro _ ⟨b,ν,hb,hν,hp,rfl⟩
    apply (le_div_iff₀ hp).mpr
    rw [secretary_eq _ hb hν, prophet_eq _ hb hν]
    exact h _ hb _ hν

theorem cn_nonneg (n : ℕ) : 0 ≤ cn n :=
  lower_cn n 0 fun d hd μ _ => by simpa using U_nonneg n hd μ

theorem lower_one : 3/4 ≤ cn 1 := by
  apply lower_cn
  intro b hb ν hν
  rw [P_one _ hν]
  simp only [U, V, Nat.cast_zero]
  linarith [step_add hν hb, le_max_left b (step ν 0), le_max_right b (step ν 0)]

end Sharp.IID.Finite

