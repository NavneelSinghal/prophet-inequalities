module

public import ProphetSecretary.Proofs.Windows.StripChordProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Linear interpolation of a table of rational upper bounds for the window profile. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Exact

def grid (j : ℕ) : ℝ := (j:ℝ)/100

def poly (v : ℕ → ℚ) : Fn := fun x =>
  let i := ⌊100*x⌋₊
  (v i:ℝ)+100*(x-grid i)*((v (i+1):ℝ)-v i)

theorem grid_succ (i : ℕ) : grid (i+1) = grid i + 1/100 := by
  unfold grid
  push_cast
  ring

theorem grid_mono : Monotone grid := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem grid_zero : grid 0 = 0 := by norm_num [grid]
theorem grid_end : grid 100 = 1 := by norm_num [grid]

theorem grid_mem {i : ℕ} (hi : i ≤ 100) : grid i ∈ unit :=
  ⟨grid_zero ▸ grid_mono (Nat.zero_le i), (grid_mono hi).trans_eq grid_end⟩

theorem poly_grid (v : ℕ → ℚ) (i : ℕ) : poly v (grid i) = v i := by
  have he : 100*grid i = (i:ℝ) := by unfold grid; ring
  simp [poly,he]

theorem poly_at (v : ℕ → ℚ) {i : ℕ} (_hi : i < 100) {x : ℝ}
    (hx : x ∈ Icc (grid i) (grid (i+1))) :
    poly v x = (v i:ℝ)+100*(x-grid i)*((v (i+1):ℝ)-v i) := by
  rcases hx.2.eq_or_lt with he|hl
  · rw [he,poly_grid,grid_succ]
    ring
  have h₁ : (i:ℝ) ≤ 100*x := by
    have hl' := hx.1
    unfold grid at hl'
    linarith
  have h₂ : ⌊100*x⌋₊ = i := by
    refine (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans h₁)).mpr ⟨h₁,?_⟩
    unfold grid at hl
    push_cast at hl
    linarith
  simp only [poly,h₂]

theorem grid_cover {x : ℝ} (hx : x ∈ unit) :
    ∃ i < 100, x ∈ Icc (grid i) (grid (i+1)) := by
  rcases hx.2.eq_or_lt with he|hl
  · exact ⟨99,by decide,by norm_num [he,grid]⟩
  have h : 0 ≤ 100*x := mul_nonneg (by norm_num) hx.1
  refine ⟨⌊100*x⌋₊,(Nat.floor_lt h).mpr ?_,?_⟩
  · norm_num
    linarith
  unfold grid
  push_cast
  exact ⟨by linarith [Nat.floor_le h],by linarith [Nat.lt_floor_add_one (100*x)]⟩

theorem poly_cont (v : ℕ → ℚ) : ContinuousOn (poly v) unit := by
  have aux (i : ℕ) (hi : i ≤ 100) : ContinuousOn (poly v) (Icc 0 (grid i)) := by
    induction i with
    | zero => rw [grid_zero,Icc_self]; exact continuousOn_singleton _ _
    | succ i ih =>
      have h := Nat.le_of_succ_le hi
      rw [← Icc_union_Icc_eq_Icc (grid_mem h).1 (grid_mono (Nat.le_succ i))]
      refine (ih h).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      have hc : Continuous (fun x => (v i:ℝ)+100*(x-grid i)*((v (i+1):ℝ)-v i)) :=
        continuous_const.add ((continuous_const.mul
          (continuous_id'.sub continuous_const)).mul continuous_const)
      exact hc.continuousOn.congr fun _ hx => poly_at v hi hx
  simpa only [grid_end,unit] using aux 100 le_rfl

theorem poly_anti {v : ℕ → ℚ} (hv : ∀ i < 100, v (i+1) ≤ v i) :
    AntitoneOn (poly v) unit := by
  have aux (i : ℕ) (hi : i ≤ 100) : AntitoneOn (poly v) (Icc 0 (grid i)) := by
    induction i with
    | zero =>
      rw [grid_zero,Icc_self]
      intro x hx y hy _
      rw [mem_singleton_iff.mp hx,mem_singleton_iff.mp hy]
    | succ i ih =>
      have h := Nat.le_of_succ_le hi
      have h₀ := (grid_mem h).1
      have h₁ := grid_mono (Nat.le_succ i)
      have hp : AntitoneOn (poly v) (Icc (grid i) (grid (i+1))) := by
        intro x hx y hy hxy
        rw [poly_at v hi hx,poly_at v hi hy]
        have hv' : (v (i+1):ℝ) ≤ v i := by exact_mod_cast hv i hi
        linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hv')]
      intro x hx y hy hxy
      rcases le_total y (grid i) with hy'|hy'
      · exact ih h ⟨hx.1,hxy.trans hy'⟩ ⟨hy.1,hy'⟩ hxy
      rcases le_total (grid i) x with hx'|hx'
      · exact hp ⟨hx',hx.2⟩ ⟨hy',hy.2⟩ hxy
      exact (hp ⟨le_rfl,h₁⟩ ⟨hy',hy.2⟩ hy').trans (ih h ⟨hx.1,hx'⟩ ⟨h₀,le_rfl⟩ hx')
  simpa only [grid_end,unit] using aux 100 le_rfl

open StripChord

theorem poly_upper {n : ℕ} {A : System n} (ha : A.base) {v : ℕ → ℚ}
    (hv : ∀ i ≤ 100, A.F (grid i) ≤ (v i:ℝ)) :
    ∀ x ∈ unit, A.F x ≤ poly v x := by
  intro x hx
  obtain ⟨i,hi,hi'⟩ := grid_cover hx
  let t := 100*(x-grid i)
  have ht : t ∈ unit := by
    have hu := hi'.2
    rw [grid_succ] at hu
    exact ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr hi'.1), by unfold t; linarith⟩
  have he : (1-t)*grid i+t*grid (i+1) = x := by
    rw [grid_succ]
    unfold t
    ring
  have hu := hv i hi.le
  have hw := hv (i+1) hi
  have h := chord_upper ha (grid_mem hi.le) (grid_mem hi) hu hw ht
  rw [he] at h
  rw [poly_at v hi hi']
  refine h.trans ?_
  rw [chord,div_le_iff₀ (den_pos ((F_pos ha (grid_mem hi.le)).trans_le hu)
    ((F_pos ha (grid_mem hi)).trans_le hw) ht)]
  change (v i:ℝ)*v (i+1) ≤ ((v i:ℝ)+t*((v (i+1):ℝ)-v i))*_
  linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (sq_nonneg ((v i:ℝ)-v (i+1)))]

end Sharp.Windows.Strip.Exact
