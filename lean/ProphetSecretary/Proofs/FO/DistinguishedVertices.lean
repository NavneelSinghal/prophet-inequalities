module

public import ProphetSecretary.Proofs.FO.DistinguishedTangent

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big

/-- The finite checks on a polygon from Appendix A.4. The last condition
is the integer cross-product test for decreasing adjacent slopes. -/
structure Vertices extends Grid where
  y : ℕ → ℝ
  last : 1 ≤ x m
  zero : y 0 = 0
  final : y m = 1
  mass : ∀ i < m, y (i+1)-y i ∈ Icc 0 (x (i+1)-x i)
  cross : ∀ i, i+1 < m →
    (y (i+2)-y (i+1))*(x (i+1)-x i) ≤ (y (i+1)-y i)*(x (i+2)-x (i+1))

namespace Vertices
open Polygon
variable (v : Vertices)

def slopeAt (i : ℕ) :=
  if i < v.m then (v.y (i+1)-v.y i)/(v.x (i+1)-v.x i) else 0

def line (i : ℕ) (s : ℝ) := v.y i + v.slopeAt i*(s-v.x i)

def envelope (s : ℝ) := sInf ((fun i => v.line i s) '' Iic v.m)

lemma width_pos {i : ℕ} (hi : i < v.m) : 0 < v.x (i+1)-v.x i :=
  sub_pos.mpr (v.inc hi.le hi (Nat.lt_succ_self _))

lemma slope_nonneg (i : ℕ) : 0 ≤ v.slopeAt i := by
  rw [slopeAt]
  split
  · next hi => exact div_nonneg (v.mass i hi).1 (v.width_pos hi).le
  · exact le_rfl

lemma anti : Antitone v.slopeAt := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i+1 < v.m
  · have h := (Nat.lt_succ_self _).trans hi
    rw [slopeAt,slopeAt,ite_eq_left hi,ite_eq_left h]
    exact (div_le_div_iff₀ (v.width_pos hi) (v.width_pos h)).mpr (v.cross i hi)
  · rw [slopeAt,ite_eq_right hi]
    exact v.slope_nonneg i

lemma gain {i : ℕ} (hi : i < v.m) :
    v.slopeAt i * (v.x (i+1)-v.x i) = v.y (i+1)-v.y i := by
  rw [slopeAt,ite_eq_left hi,div_mul_cancel₀ _ (v.width_pos hi).ne']

lemma endpoints {i j : ℕ} (hj : j ≤ v.m) (h : i ≤ j) :
    v.slopeAt j * (v.x j - v.x i) ≤ v.y j - v.y i ∧
    v.y j - v.y i ≤ v.slopeAt i * (v.x j - v.x i) := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨hl,hu⟩ := ih (Nat.le_of_succ_le hj)
    have hw := (v.width_pos hj).le
    have d := sub_nonneg.mpr (v.inc.monotoneOn (hij.trans (Nat.le_of_succ_le hj))
      (Nat.le_of_succ_le hj) hij)
    have g := v.gain hj
    constructor
    · have h := v.anti (Nat.le_succ j)
      linarith only [g,hl,mul_le_mul_of_nonneg_right h d, mul_le_mul_of_nonneg_right h hw]
    · linarith only [g,hu,mul_le_mul_of_nonneg_right (v.anti hij) hw]

lemma line_at_node {i j : ℕ} (hi : i ≤ v.m) (hj : j ≤ v.m) :
    v.y j ≤ v.line i (v.x j) := by
  unfold line
  rcases le_total i j with h|h
  · linarith only [(v.endpoints hj h).2]
  · linarith only [(v.endpoints hi h).1]

lemma le_line {i : ℕ} (hi : i ≤ v.m) (x : ℝ) : v.envelope x ≤ v.line i x :=
  csInf_le (((finite_Iic v.m).image _).bddBelow) (mem_image_of_mem _ hi)

lemma le_envelope {b x : ℝ} (h : ∀ i ≤ v.m, b ≤ v.line i x) : b ≤ v.envelope x := by
  apply le_csInf ((show (Iic v.m).Nonempty from nonempty_Iic).image _)
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

lemma at_node {i : ℕ} (hi : i ≤ v.m) : v.envelope (v.x i) = v.y i :=
  le_antisymm (by simpa [line] using v.le_line hi (v.x i))
    (v.le_envelope (fun j hj => v.line_at_node hj hi))

lemma line_mix (i : ℕ) (x y u : ℝ) :
    v.line i (mix u x y) = mix u (v.line i x) (v.line i y) := by
  unfold line mix; ring

lemma concavity (x y : ℝ) {u : ℝ} (hu : u ∈ unitI) :
    mix u (v.envelope x) (v.envelope y) ≤ v.envelope (mix u x y) := by
  apply v.le_envelope
  intro i hi
  rw [line_mix]
  exact mix_le hu (v.le_line hi x) (v.le_line hi y)

lemma flat {s : ℝ} (hs : v.x v.m ≤ s) : v.envelope s = 1 := by
  apply le_antisymm
  · simpa [line,slopeAt,v.final] using v.le_line (le_refl v.m) s
  apply v.le_envelope
  intro i hi
  have b := v.line_at_node hi (le_refl v.m)
  rw [v.final] at b
  exact b.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub hs le_rfl) (v.slope_nonneg i)) _)

lemma affine {i : ℕ} (hi : i < v.m) {u : ℝ} (hu : u ∈ unitI) :
    v.envelope (mix u (v.x i) (v.x (i+1))) =
      mix u (v.envelope (v.x i)) (v.envelope (v.x (i+1))) := by
  apply le_antisymm _ (v.concavity _ _ hu)
  apply (v.le_line hi.le _).trans
  rw [line_mix,v.at_node hi.le,v.at_node hi,line,line,v.gain hi]
  simp

/-- A concave polygon constructed from the finite vertex conditions.
It is the lower envelope of the affine extensions of the cell segments,
including the constant line for the tail. -/
def polygon : Polygon where
  toGrid := v.toGrid
  F := v.envelope
  last := v.last
  zero := by simpa [v.start,v.zero] using v.at_node (Nat.zero_le v.m)
  flat := fun _ h => v.flat h
  affine := fun _ hi _ hu => v.affine hi hu
  slopes := fun i hi => by rw [v.at_node hi,v.at_node hi.le]; exact v.mass i hi
  concave := fun x _ y _ _ hu => v.concavity x y hu

end Vertices
end Sharp.FO.Big
