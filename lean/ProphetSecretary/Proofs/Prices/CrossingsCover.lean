module

public import ProphetSecretary.Proofs.Prices.CrossingsExpand
import Mathlib.Tactic.Linarith

/-! Cover the smaller rectangle of reverse arrival clocks by the
crossing boxes, ran.tex:506–526. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open PS Flow

variable {A S : Finset ℕ} {u : Finset ℕ → ℝ} {δ : ℕ → ℝ}

/-- Visit coordinates in increasing order. Inserting a new coordinate
preserves the lower bounds for every previously skipped coordinate. -/
private theorem choose_box (ha : ∀ S ⊆ A, ∀ T ⊆ S, u S ≤ u T)
    (hm : ∀ S ⊆ A, ∀ i ∈ A, i ∉ S → u S - u (insert i S) ≤ δ i)
    (z : ℕ → ℝ) (B : Finset ℕ) (hB : B ⊆ A) :
    ∃ S ⊆ B, (∀ i ∈ S, z i ≤ u S) ∧ ∀ i ∈ B, i ∉ S → u S - δ i ≤ z i := by
  induction B using Finset.induction_on_max_value z with
  | empty => exact ⟨∅,by simp⟩
  | insert i B hi hz ih =>
    have hBA := (Finset.subset_insert i B).trans hB
    obtain ⟨S,hS,hs,hr⟩ := ih hBA
    have hSA := hS.trans hBA
    have hiS : i ∉ S := fun h => hi (hS h)
    by_cases h : z i ≤ u (insert i S)
    · have hsub := Finset.insert_subset_insert i hS
      have hle := ha _ (hsub.trans hB) S (Finset.subset_insert _ _)
      refine ⟨insert i S,hsub,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact h
        exact (hz j (hS hj)).trans h
      · intro j hj hn
        rw [Finset.mem_insert,not_or] at hn
        exact
          ((sub_le_sub_right hle _).trans (hr j ((Finset.mem_insert.mp hj).resolve_left hn.1) hn.2))
    · refine ⟨S,hS.trans (Finset.subset_insert i B),hs,?_⟩
      intro j hj hn
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have hd := hm S hSA j (hB (Finset.mem_insert_self _ _)) hiS
        linarith
      exact hr j hj hn

private def coord (S : Finset ℕ) (δ : ℕ → ℝ) (t : ℝ) (i : ℕ) : Set ℝ :=
  if i ∈ S then Icc 0 t else Icc (t-δ i) (1-δ i)

private def box (A S : Finset ℕ) (δ : ℕ → ℝ) (t : ℝ) : Set (A → ℝ) :=
  univ.pi (fun i => coord S δ t i)

private def vol (A : Finset ℕ) := Measure.pi (fun _ : A => (volume : Law))

private theorem box_finite (A S : Finset ℕ) (δ : ℕ → ℝ) (t : ℝ) :
    vol A (box A S δ t) ≠ ⊤ := by
  rw [vol,box,Measure.pi_pi]
  apply ENNReal.prod_ne_top
  intro i _
  unfold coord
  split <;> rw [volume_Icc] <;> exact ENNReal.ofReal_ne_top

private theorem box_volume (hS : S ⊆ A) (δ : ℕ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (vol A).real (box A S δ t) = weight A S t := by
  rw [measureReal_def,vol,box,Measure.pi_pi,ENNReal.toReal_prod,
    ← Finset.prod_subtype (p:=fun i => i ∈ A) A (fun _ => Iff.rfl)
      (fun i => (volume (coord S δ t i)).toReal),← Finset.prod_sdiff hS]
  have hi : ∀ i ∈ S, (volume (coord S δ t i)).toReal = t := by
    intro i hi
    rw [coord,ite_eq_left hi,volume_Icc,sub_zero,ENNReal.toReal_ofReal ht.1]
  have ho : ∀ i ∈ A \ S, (volume (coord S δ t i)).toReal = 1-t := by
    intro i hi
    rw [coord,ite_eq_right (Finset.mem_sdiff.mp hi).2,volume_Icc,sub_sub_sub_cancel_right,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  rw [Finset.prod_congr rfl hi,Finset.prod_congr rfl ho,Finset.prod_const,Finset.prod_const,
    Finset.card_sdiff_of_subset hS,mul_comm]
  rfl

theorem cover_bound : CoverBound := by
  intro A u δ hu hd ha hm
  let D : Set (A → ℝ) := univ.pi fun i => Icc 0 (1-δ i)
  let C := fun S => box A S δ (u S)
  have he : (vol A).real D = ∏ i ∈ A, (1-δ i) := by
    unfold D
    rw [measureReal_def,vol,Measure.pi_pi,ENNReal.toReal_prod,
      Finset.prod_subtype (p:=fun i => i ∈ A) A (fun _ => Iff.rfl)]
    apply Finset.prod_congr rfl
    intro i _
    rw [volume_Icc,sub_zero,ENNReal.toReal_ofReal (sub_nonneg.mpr (hd i i.property).2)]
  have hc : D ⊆ ⋃ S ∈ A.powerset, C S := by
    intro w hw
    let z := fun i : ℕ => if hi : i ∈ A then w ⟨i,hi⟩ else 0
    obtain ⟨S,hS,hs,hr⟩ := choose_box ha hm z A (Finset.Subset.refl _)
    refine mem_iUnion₂.mpr ⟨S,Finset.mem_powerset.mpr hS,?_⟩
    intro i _
    have hi : z i = w i := dite_eq_left i.property
    have hw' := hw i (mem_univ _)
    dsimp only [coord]
    split
    next hi' => exact ⟨hw'.1,hi.ge.trans (hs i hi')⟩
    next hi' => exact ⟨(hr i i.property hi').trans_eq hi,hw'.2⟩
  have hf : vol A (⋃ S ∈ A.powerset, C S) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun S _ => box_finite A S δ (u S))
      (measure_biUnion_finset_le A.powerset C)
  rw [← he]
  exact (measureReal_mono hc hf).trans ((measureReal_biUnion_finset_le A.powerset C).trans_eq
    (Finset.sum_congr rfl fun S hS => box_volume (Finset.mem_powerset.mp hS) δ
      (hu S (Finset.mem_powerset.mp hS))))

end Sharp.Prices.Crossings
