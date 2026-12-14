module

public import ProphetSecretary.Proofs.FO.DistinguishedCode
public import ProphetSecretary.Proofs.FO.DistinguishedStep

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Large.Constants
open Big

lemma spos : (0:ℝ) < scale := by norm_num [scale]
lemma one_eq : (one:ℝ) = (scale:ℝ)^4 := by rw [one,Nat.cast_pow]
lemma one_pos : (0:ℝ) < one := by rw [one_eq]; exact pow_pos spos _
lemma target_eq : (A:ℝ)/scale = 0.74544034 := by norm_num [A,scale]
lemma base_cast {c : ℕ} (hc : c ≤ scale) :
    ((scale^2-c*A : ℕ) : ℝ) = (scale:ℝ)^2-c*A := by
  have h : c*A ≤ scale^2 := by
    rw [sq]
    exact Nat.mul_le_mul hc (by decide)
  rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_pow]

lemma sumCells_eq (N : ℕ → Node) (f : Node → Node → ℕ) (m : ℕ) :
    (sumCells N f m : ℝ) = ∑ i ∈ Finset.range m, (f (N i) (N (i+1)) : ℝ) := by
  induction m with
  | zero => simp [sumCells]
  | succ i ih => rw [sumCells,Nat.cast_add,ih,Finset.sum_range_succ]

variable {N : ℕ → Node} {B c m : ℕ} {g : Polygon}

lemma cells_zero (h : cellsCheck N B m = true) : (N 0).P = 0 := by
  induction m with
  | zero => simpa only [cellsCheck,Nat.beq_eq] using h
  | succ m ih => exact ih (Bool.and_eq_true_iff.mp h).2

lemma cell_ok (h : cellsCheck N B m = true) {i : ℕ} (hi : i < m) :
    (N i).y ≤ scale ∧ (N (i+1)).y ≤ (N i).y ∧ arg B (N i).y ≤ 940*step ∧
    (N (i+1)).P = (N i).P+((N (i+1)).x-(N i).x)*(scale-(N i).y) := by
  have e : cellCheck B (N i) (N (i+1)) = true := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [cellsCheck,Bool.and_eq_true] at h
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hs
      · exact h.1
      · exact ih h.2 hs
  simpa only [cellCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,and_assoc] using e

def stepScore (g : Polygon) (N : ℕ → Node) (B c : ℕ)
    (h : cellsCheck N B g.m = true) (hc : 0 < c) (hc' : c ≤ scale) : StepScore g where
  a := (A:ℝ)/scale
  B := (B:ℝ)/scale
  cost := (c:ℝ)/scale
  y := fun i => (N i).y/(scale:ℝ)
  ha := by rw [target_eq]; norm_num
  hB := div_nonneg (Nat.cast_nonneg _) spos.le
  hc := ⟨div_pos (by exact_mod_cast hc) spos,(div_le_one spos).mpr (by exact_mod_cast hc')⟩
  hy := fun _ hi => ⟨div_nonneg (Nat.cast_nonneg _) spos.le,
    (div_le_one spos).mpr (by exact_mod_cast (cell_ok h hi).1)⟩
  dec := fun i hi => div_le_div_of_nonneg_right
    (by exact_mod_cast (cell_ok h ((Nat.lt_succ_self i).trans hi)).2.1) spos.le

lemma width_cast (hx : ∀ i ≤ g.m, g.x i = (N i).x/(scale:ℝ)) {i : ℕ} (hi : i < g.m) :
    g.width i (i+1) = ((N (i+1)).x-(N i).x : ℕ)/(scale:ℝ) := by
  have xy := g.nod_le hi (Nat.le_succ i)
  rw [hx _ hi.le,hx _ hi] at xy
  have le : (N i).x ≤ (N (i+1)).x := by
    exact_mod_cast (div_le_div_iff_of_pos_right spos).mp xy
  rw [Polygon.width,hx _ hi.le,hx _ hi,Nat.cast_sub le,sub_div]

lemma nodeP_cast (hx : ∀ i ≤ g.m, g.x i = (N i).x/(scale:ℝ))
    (h : cellsCheck N B g.m = true) (hc : 0 < c) (hc' : c ≤ scale) :
    ∀ i ≤ g.m, (N i).P/(scale:ℝ)^2 =
      nodeP (stepScore g N B c h hc hc').score (g.x i) := by
  intro i hi
  rw [StepScore.nodeP_eq _ hi]
  induction i with
  | zero => simp [cells_zero h]
  | succ i ih =>
    obtain ⟨hy,-,-,he⟩ := cell_ok h hi
    rw [Finset.sum_range_succ,← ih (Nat.le_of_succ_le hi),he,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub hy,width_cast hx hi]
    simp only [stepScore]
    have := spos
    field_simp

lemma ceil_lower (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≤ (ceil a b : ℝ)*b := by
  have h := Nat.lt_mul_div_succ (a+b-1) hb
  have h' : a ≤ ceil a b*b := by
    rw [ceil,Nat.mul_comm]
    rw [Nat.mul_succ] at h
    omega
  exact_mod_cast h'

end Sharp.FO.Large.Constants
