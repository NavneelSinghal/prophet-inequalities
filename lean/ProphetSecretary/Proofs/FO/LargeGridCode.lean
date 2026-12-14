module

public import ProphetSecretary.Proofs.FO.LargeCover
public import ProphetSecretary.Proofs.FO.LargePolygonCode

/-! Increasing grid coordinates, nonincreasing slopes, and supporting lines
for the polygon in free-order/supplement/large.py. All comparisons are made
before division by the grid scale. -/

@[expose] public section

namespace Sharp.FO.Large
open Set Big

namespace GridCheck

def every (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test n && every test n

theorem every_sound {test : ℕ → Bool} {m : ℕ} (h : every test m = true) :
    ∀ i < m, test i = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [every,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    · exact ih h.2 _ hlt

def cell (a b : Node) : Bool :=
  decide (a.x < b.x ∧ a.C ≤ b.C ∧ b.C-a.C ≤ b.x-a.x)

def cross (a b c : Node) : Bool :=
  decide ((c.C-b.C)*(b.x-a.x) ≤ (b.C-a.C)*(c.x-b.x))

theorem vertices {m : ℕ} {N : ℕ → Node}
    (h0 : (N 0).x = 0) (hy0 : (N 0).C = 0) (hl : scale ≤ (N m).x)
    (hy : (N m).C = scale)
    (hc : ∀ i < m, cell (N i) (N (i+1)) = true)
    (hk : ∀ i, i+1 < m → cross (N i) (N (i+1)) (N (i+2)) = true) :
    ∃ v : Vertices, v.m = m ∧ (∀ i ≤ m, v.x i = ((N i).x:ℝ)/scale) ∧
      ∀ i ≤ m, v.y i = ((N i).C:ℝ)/scale := by
  have hs := polygon_scale_pos
  refine ⟨{
    m := m
    x := fun i => (N i).x / (scale:ℝ)
    y := fun i => (N i).C / (scale:ℝ)
    start := by simp [h0]
    zero := by simp [hy0]
    last := (one_le_div hs).mpr (Nat.cast_le.mpr hl)
    final := by rw [hy,div_self hs.ne']
    inc := ?_
    mass := ?_
    cross := ?_ },rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    exact (div_lt_div_iff_of_pos_right hs).mpr
      (Nat.cast_lt.mpr (of_decide_eq_true (hc i hi)).1)
  · intro i hi
    obtain ⟨ha,hb,hw⟩ := of_decide_eq_true (hc i hi)
    have h := (Nat.cast_le (α := ℝ)).mpr hw
    rw [Nat.cast_sub ha.le,Nat.cast_sub hb] at h
    exact ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hs.le),
      by rw [← sub_div,← sub_div]; exact div_le_div_of_nonneg_right h hs.le⟩
  · intro i hi
    obtain ⟨ha,hb,_⟩ := of_decide_eq_true (hc i (Nat.lt_of_succ_lt hi))
    obtain ⟨ha',hb',_⟩ := of_decide_eq_true (hc (i+1) hi)
    have h := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true (hk i hi))
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha.le,Nat.cast_sub ha'.le,
      Nat.cast_sub hb,Nat.cast_sub hb'] at h
    simp only [← sub_div,div_mul_div_comm]
    exact div_le_div_of_nonneg_right h (mul_nonneg hs.le hs.le)

end GridCheck

def gridCheck (r : Rect) (B c : ℕ) (p : Params) (m : ℕ) (N : ℕ → Node) (f : ℕ → Face) : Bool :=
  decide (r.d₀ < scale ∧ 2*r.d₁ ≤ B ∧ B ≤ 12*scale ∧ scale ≤ 2*c ∧ c ≤ scale ∧
    (N 0).x = 0 ∧ (N 0).C = 0 ∧ scale ≤ (N m).x ∧ (N m).C = scale ∧ (N m).x ≤ 2048*scale) &&
  checkParams r.d₁ r.v₁ p &&
  GridCheck.every (fun i => GridCheck.cell (N i) (N (i+1)) &&
    checkFace r.d₁ p (f i) (N i) (N (i+1))) m &&
  GridCheck.every (fun i => GridCheck.cross (N i) (N (i+1)) (N (i+2))) (m-1)

end Sharp.FO.Large
