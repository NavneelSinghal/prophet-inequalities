module

public import ProphetSecretary.Proofs.Fixed.GainLeft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The right chord in fix.tex:521–539. Expand B into monomials of
the indicators with nonnegative coefficients. For a monomial already
present at α use the bound 1. Otherwise one absent indicator suffices
to bound the mean of the entire monomial by the chord parameter t. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

variable {F : Reduction} {A B S : Finset ℕ} {i : ℕ} {H s t : ℝ} {p : ℕ → ℝ}

def Chord (p : ℕ → ℝ) (S A : Finset ℕ) (t : ℝ) (f : Finset ℕ → ℝ) :=
  expect p S f ≤ (1-t)*f A + t*f S

namespace Chord

theorem congr {f g : Finset ℕ → ℝ} (hf : Chord p S A t f) (hA : A ⊆ S)
    (he : ∀ B ⊆ S, f B = g B) : Chord p S A t g := by
  have hh : expect p S f = expect p S g :=
    Finset.sum_congr rfl fun B hB => by rw [he B (Finset.mem_powerset.mp hB)]
  unfold Chord
  rw [← hh, ← he A hA, ← he S le_rfl]
  exact hf

theorem add {f g : Finset ℕ → ℝ} (hf : Chord p S A t f) (hg : Chord p S A t g) :
    Chord p S A t (fun B => f B + g B) := by
  unfold Chord at *
  rw [expect_add]
  linarith only [hf,hg]

theorem mul {f : Finset ℕ → ℝ} (hf : Chord p S A t f) {c : ℝ} (hc : 0 ≤ c) :
    Chord p S A t (fun B => c * f B) := by
  unfold Chord at *
  rw [expect_mul]
  exact (mul_le_mul_of_nonneg_left hf hc).trans_eq (by ring)

theorem sum {J : Type} (T : Finset J) (f : J → Finset ℕ → ℝ)
    (hf : ∀ i ∈ T, Chord p S A t (f i)) :
    Chord p S A t (fun B => ∑ i ∈ T, f i B) := by
  unfold Chord at *
  unfold expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hf

theorem inclusion (hp : ∀ i ∈ S, p i ∈ Icc 0 1) (hr : ∀ i ∈ S, i ∉ A → p i ≤ t)
    {T : Finset ℕ} (hT : T ⊆ S) : Chord p S A t (fun B => ind (T ⊆ B)) := by
  unfold Chord
  dsimp only
  rw [show ind (T ⊆ S) = 1 by simp [ind,hT], mul_one]
  by_cases ha : T ⊆ A
  · rw [show ind (T ⊆ A) = 1 by simp [ind,ha], mul_one, sub_add_cancel]
    refine le_trans (expect_mono hp (g := fun _ => 1) ?_) (expect_const _ _ _).le
    intro B _
    unfold ind
    split <;> simp
  · rw [show ind (T ⊆ A) = 0 by simp [ind,ha], mul_zero, zero_add]
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp ha
    refine le_trans (expect_mono hp (g := fun B => ind (i ∈ B)) ?_)
      ((expect_mem p (hT hi)).le.trans (hr _ (hT hi) hni))
    intro B _
    by_cases hB : T ⊆ B
    · simp [ind,hB,hB hi]
    · simp [ind,hB]
      split <;> simp

end Chord

def coeff (F : Reduction) (T : Finset ℕ) :=
  ∫ z in (0:ℝ)..1, ∏ i ∈ T, F.E.odds i*z

theorem coeff_ge (h : F.base) (hA : ↑A ⊆ F.labels) : 0 ≤ coeff F A :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hz =>
    Finset.prod_nonneg fun _ hi => mul_nonneg (odds_pos h (hA hi)).le hz.1

theorem duration_expand (F : Reduction) (A : Finset ℕ) :
    duration F A = ∑ T ∈ A.powerset, coeff F T := by
  unfold duration gen coeff
  simp_rw [Finset.prod_one_add]
  exact intervalIntegral.integral_finsetSum
    (f := fun T z => ∏ i ∈ T, F.E.odds i*z)
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)

def term (F : Reduction) (J B : Finset ℕ) := ind (J ⊆ B) * duration F (B \ J)

theorem term_expand (F : Reduction) (J : Finset ℕ) (hB : B ⊆ S) :
    term F J B = ∑ T ∈ (S \ J).powerset, coeff F T * ind (T ∪ J ⊆ B) := by
  unfold term
  rw [duration_expand]
  by_cases hJ : J ⊆ B
  · rw [show ind (J ⊆ B) = 1 by simp [ind,hJ], one_mul]
    have he : (B \ J).powerset = (S \ J).powerset.filter (fun T => T ∪ J ⊆ B) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.union_subset_iff]
      constructor
      · intro h
        exact ⟨fun _ hi => Finset.mem_sdiff.mpr
          ⟨hB (Finset.mem_sdiff.mp (h hi)).1,(Finset.mem_sdiff.mp (h hi)).2⟩,
          fun _ hi => (Finset.mem_sdiff.mp (h hi)).1,hJ⟩
      · exact fun ⟨h,h',_⟩ _ hi => Finset.mem_sdiff.mpr
          ⟨h' hi,(Finset.mem_sdiff.mp (h hi)).2⟩
    rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases h : T ∪ J ⊆ B <;> simp [ind,h]
  · rw [show ind (J ⊆ B) = 0 by simp [ind,hJ], zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro T _
    have ht : ¬T ∪ J ⊆ B := fun h => hJ (Finset.union_subset_iff.mp h).2
    simp [ind,ht]

theorem term_chord (h : F.base) (hS : ↑S ⊆ F.labels) (hA : A ⊆ S)
    (hp : ∀ i ∈ S, p i ∈ Icc 0 1) (hr : ∀ i ∈ S, i ∉ A → p i ≤ t)
    {J : Finset ℕ} (hJ : J ⊆ S) : Chord p S A t (term F J) := by
  refine Chord.congr (Chord.sum (S \ J).powerset
    (fun T B => coeff F T * ind (T ∪ J ⊆ B)) ?_) hA
      (fun B hB => (term_expand F J hB).symm)
  intro T hT
  have ht := (Finset.mem_powerset.mp hT).trans Finset.sdiff_subset
  exact (Chord.inclusion hp hr (Finset.union_subset ht hJ)).mul
    (coeff_ge h (fun _ hi => hS (ht hi)))

theorem b_expand (F : Reduction) (s : ℝ) (hB : B ⊆ S) :
    b F s B = s*term F ∅ B + ∑ i ∈ S, F.E.odds i*F.e i*term F {i} B := by
  unfold b
  rw [show term F ∅ B = duration F B by simp [term,ind]]
  congr 1
  refine (Finset.sum_congr rfl (g := fun i => F.E.odds i*F.e i*term F {i} B) ?_).trans
    (Finset.sum_subset hB ?_)
  · intro i hi
    simp [term,ind,hi,Finset.sdiff_singleton_eq_erase]
  · intro i _ hi
    simp [term,ind,hi]

theorem b_chord (h : F.base) (hS : ↑S ⊆ F.labels) (hA : A ⊆ S)
    (he : ∀ i ∈ F.labels, 0 ≤ F.e i)
    (hp : ∀ i ∈ S, p i ∈ Icc 0 1) (hr : ∀ i ∈ S, i ∉ A → p i ≤ t) :
    Chord p S A t (b F F.a) := by
  refine Chord.congr (Chord.add ((term_chord h hS hA hp hr
    (Finset.empty_subset S)).mul (a_mem h).1.le) (Chord.sum S
      (fun i B => F.E.odds i*F.e i*term F {i} B) ?_)) hA
    (fun B hB => (b_expand F F.a hB).symm)
  intro i hi
  exact (term_chord h hS hA hp hr (Finset.singleton_subset_iff.mpr hi)).mul
    (mul_nonneg (odds_pos h (hS hi)).le (he i (hS hi)))

theorem right_mean (h : F.base) (hA : ↑A ⊆ F.labels)
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hs : F.a ≤ s)
    (hp : ∀ i ∈ (finite h).toFinset, p i ∈ Icc 0 1)
    (hr : ∀ i ∈ (finite h).toFinset, i ∉ A → p i ≤ (s-F.a)/(1-F.a)) :
    expect p (finite h).toFinset (b F s) - b F F.a A ≤ (s-F.a)*F.Lavg H := by
  let S := (finite h).toFinset
  let t := (s-F.a)/(1-F.a)
  have hα := sub_pos.mpr (a_mem h).2
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs) hα.le
  have hh : expect p S (b F s) ≤ expect p S (fun B =>
      b F F.a B + (s-F.a)*duration F S) := by
    apply expect_mono hp
    intro B hB
    rw [← sub_le_iff_le_add', b_time]
    exact mul_le_mul_of_nonneg_left (duration_mono h (all_sub h) hB) (sub_nonneg.mpr hs)
  rw [expect_add, expect_const] at hh
  have hc : expect p S (b F F.a) ≤ (1-t)*b F F.a A + t*b F F.a S :=
    b_chord h (all_sub h) (sub_all h hA) (fun i hi => (he i hi).1) hp hr
  have hch := mul_le_mul_of_nonneg_left (chord_bound h hA he) ht
  have hstep := congrArg (fun x => x*duration F S)
    (show t*(1-F.a) = s-F.a from div_mul_cancel₀ _ hα.ne')
  have hstep' := congrArg (fun x => x*F.Lavg H)
    (show t*(1-F.a) = s-F.a from div_mul_cancel₀ _ hα.ne')
  have htime := congrArg (fun x => t*x) (b_time F S F.a 1)
  linarith only [hh,hc,hch,hstep,hstep',htime]

end Sharp.Fixed.Gain
