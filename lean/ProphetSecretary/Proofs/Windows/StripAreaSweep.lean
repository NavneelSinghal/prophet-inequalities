module

public import ProphetSecretary.Proofs.Windows.StripArea
public import ProphetSecretary.Proofs.Windows.StripWeightsGrid
import Mathlib.Tactic.Linarith

/-! The reverse sweep in Bounds.build of verify.cpp with the short
checks of tools/window_envelope.py. The ordinate stored at i was checked
at i+1. Consequently both endpoints of a fine cell are lower bounds at
its right endpoint, so the entire interpolant is a lower bound there. -/

@[expose] public section
open Real Set
namespace Sharp.Windows.StripChord

inductive Witness where
  | inherited
  | clash (k a : ℕ)
  | area (a b : ℕ)

def Witness.check (L U cum fine early : ℕ → ℤ) (i : ℕ) : Witness → Bool
  | .inherited => decide (fine (i-1) = StripChord.inherited L i (fine i) (early i))
  | .clash k a => StripChord.clash L U i (fine (i-1)) k a
  | .area a b => StripChord.area U cum i (fine (i-1)) a b

def sweepOK (L U cum fine early : ℕ → ℤ) (w : ℕ → Witness) : Bool :=
  prepOK U cum && (List.range 4000).all fun i =>
    (w (i+1)).check L U cum fine early (i+1)

variable {n : ℕ} {A : System n} {L U cum fine early : ℕ → ℤ} {w : ℕ → Witness} {i : ℕ}

structure Lower (A : System n) (fine : ℕ → ℤ) : Prop where
  base : A.base
  node : ∀ i ≤ 4000, (fine i:ℝ)/S ≤ A.F ((i:ℝ)/4000)
  next : ∀ i < 4000, (fine i:ℝ)/S ≤ A.F ((↑(i+1:ℕ):ℝ)/4000)

theorem Witness.sound (h : Coarse A L U) (hp : prepOK U cum = true)
    (hi : i < 4000) (he : (early (i+1):ℝ)/S ≤ A.F ((↑(i+1:ℕ):ℝ)/4000))
    (hf : (fine (i+1):ℝ)/S ≤ A.F ((↑(i+1:ℕ):ℝ)/4000)) {w : Witness}
    (hw : w.check L U cum fine early (i+1) = true) :
    (fine i:ℝ)/S ≤ A.F ((↑(i+1:ℕ):ℝ)/4000) := by
  cases w <;> simp only [Witness.check,Nat.add_sub_cancel,decide_eq_true_eq] at hw
  · rw [hw]
    exact inherited_sound h hi hf he
  · exact clash_sound h hi hw
  · exact area_sound h hp hw

theorem sweep_sound (h : Coarse A L U) (hlast : (fine 4000:ℝ)/S ≤ A.g)
    (he : ∀ j ∈ Ioc (0:ℕ) 4000, (early j:ℝ)/S ≤ A.F ((j:ℝ)/4000))
    (hok : sweepOK L U cum fine early w = true) : Lower A fine := by
  rw [sweepOK,Bool.and_eq_true,List.all_eq_true] at hok
  have step (i : ℕ) (hi : i < 4000) := fun hf =>
    Witness.sound h hok.1 hi (he (i+1) ⟨Nat.succ_pos _,hi⟩) hf
      (hok.2 i (List.mem_range.mpr hi))
  have node (i : ℕ) (hi : i ≤ 4000) : (fine i:ℝ)/S ≤ A.F ((i:ℝ)/4000) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      norm_num
      rw [Strip.Exact.profile_end h.base]
      exact hlast
    | of_succ j hj ih =>
      exact inherit_le h.base (Nat.le_succ j) hj (step j hj ih)
  exact ⟨h.base,node,fun i hi => step i hi (node _ hi)⟩

theorem Lower.cell (h : Lower A fine) (hi : i < 4000) {x : ℝ}
    (hx : x ∈ Icc ((i:ℝ)/4000) ((↑(i+1:ℕ):ℝ)/4000)) :
    (fine i:ℝ)/S ≤ A.F x ∧ (fine (i+1):ℝ)/S ≤ A.F x := by
  have hu := tick_mem (show i+1 ≤ 4000 from hi)
  have hv : x ∈ unit := ⟨(tick_mem hi.le).1.trans hx.1, hx.2.trans hu.2⟩
  have hl := Strip.Exact.profile_anti h.base hv hu hx.2
  exact ⟨(h.next i hi).trans hl, (h.node (i+1) hi).trans hl⟩

theorem Lower.mesh (h : Lower A fine) {a : Test} {f : Fn} (hm : a.m = 4000)
    (hf : Strip.WeightsMesh.Affine a f)
    (hn : ∀ i ≤ 4000, f (a.t i) = (fine i:ℝ)/S) :
    ∀ x ∈ unit, f x ≤ A.F x := by
  intro x hx
  have hp : 0 < a.m := by omega
  obtain ⟨i,hi,hu,_⟩ := Strip.WeightsMesh.cell hp hx
  rw [hf.at_node hp hi hu,hn _ (by omega),hn _ (by omega)]
  have he : x ∈ Icc ((i:ℝ)/4000) ((↑(i+1:ℕ):ℝ)/4000) := by
    simpa only [Test.t,hm,Nat.cast_ofNat] using hu
  obtain ⟨hl,hr⟩ := h.cell (by omega : i < 4000) he
  have hlo : 0 ≤ (x-a.t i)*(a.m:ℝ) :=
    mul_nonneg (sub_nonneg.mpr hu.1) (Nat.cast_nonneg _)
  have hhi : (x-a.t i)*(a.m:ℝ) ≤ 1 := by
    have hh := he.2
    unfold Test.t
    rw [hm]
    push_cast at hh ⊢
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hhi),
    mul_le_mul_of_nonneg_left hr hlo]

end Sharp.Windows.StripChord
