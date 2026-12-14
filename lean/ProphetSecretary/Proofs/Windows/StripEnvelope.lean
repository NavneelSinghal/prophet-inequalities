module

public import ProphetSecretary.Proofs.Windows.StripInitial
public import ProphetSecretary.Proofs.Windows.StripPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two polygons at a single iteration. Checking the order and cap at
the vertices suffices since the two interpolations share a grid. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact

abbrev Vertices := ℕ → ℚ
def clip (v : Vertices) : Vertices := fun i => min (v i) (12/5)
def descending (v : Vertices) : Bool :=
  (List.range 100).all fun i => decide (v (i+1) ≤ v i)
def baseOK (g : ℚ) (v : Vertices) : Bool :=
  (List.range 101).all fun i => decide (g/(1-g*(1-(i:ℚ)/100)) ≤ v i)

def Inputs {m : ℕ} (a : System m) (g : ℚ) :=
  a.base ∧ 1 < a.time 1 ∧ a.g = g ∧ 2.4 - 1 < 2*a.g

def Covers (g : ℚ) (v : Vertices) : Prop :=
  ∀ {m : ℕ} {a : System m}, Inputs a g → ∀ i ≤ 100, a.F (grid i) ≤ (v i:ℝ)

variable {m : ℕ} {a : System m} {g : ℚ} {v : Vertices}

theorem start (h : baseOK g v = true) : Covers g v := by
  intro m a ha i hi
  have hh := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))
  have he := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at he
  refine (initial_bound ha.1 (grid_mem hi)).trans ?_
  rw [ha.2.2.1,grid]
  exact he

theorem poly_le {w : Vertices} (h : ∀ i ≤ 100, v i ≤ w i) {x : ℝ} (hx : x ∈ unit) :
    poly v x ≤ poly w x := by
  obtain ⟨i,hi,hl,hr⟩ := grid_cover hx
  rw [poly_at v hi ⟨hl,hr⟩,poly_at w hi ⟨hl,hr⟩]
  rw [grid_succ] at hr
  have h₀ : 0 ≤ 1-100*(x-grid i) := by linarith
  have h₁ : 0 ≤ 100*(x-grid i) := by linarith
  have he := mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr (h i hi.le)) h₀
  have hf := mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr (h (i+1) hi)) h₁
  linarith only [he,hf]

theorem poly_const (c : ℚ) (x : ℝ) : poly (fun _ => c) x = c := by simp [poly]

theorem upper (h : Covers g v) (ha : Inputs a g) (ho : descending v = true) :
    Profile.Upper a (poly v) (poly (clip v)) := by
  have hv := h ha
  have hd (i : ℕ) (hi : i < 100) : v (i+1) ≤ v i :=
    of_decide_eq_true (List.all_eq_true.mp ho _ (List.mem_range.mpr hi))
  refine ⟨ha.1,ha.2.1,ha.2.2.2,poly_anti hd,poly_anti (fun i hi =>
    min_le_min (hd i hi) le_rfl),?_⟩
  intro x hx
  refine ⟨poly_upper ha.1 hv x hx,?_,le_min ?_ ?_⟩
  · rw [ha.2.2.1,← poly_const g x]
    apply poly_le _ hx
    intro i hi
    refine le_min (Rat.cast_le (K := ℝ) |>.mp ?_) ?_
    · rw [← ha.2.2.1]
      exact (Profile.F_lower ha.1 (grid_mem hi)).trans (hv i hi)
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [← ha.2.2.1]
      exact ha.1.2.2.1.2.le.trans (by norm_num)
  · exact poly_le (fun i _ => min_le_left _ _) hx
  · have hh := poly_le (v := clip v) (w := fun _ => 12/5) (fun i _ => min_le_right _ _) hx
    rw [poly_const] at hh
    exact hh.trans (by norm_num)

end Sharp.Windows.Strip.Exact
