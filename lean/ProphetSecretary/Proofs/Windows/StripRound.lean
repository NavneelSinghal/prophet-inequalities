module

public import ProphetSecretary.Proofs.Windows.StripExactInput

/-! A polygon improvement uses the old polygon throughout a pass. At
each vertex we may also retain the previous upper bound or use the
newly verified bound on the vertex immediately to the left. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact

def Advance (g : ℚ) (v w : Vertices) (l r : ℕ) : Prop :=
  ∀ {m : ℕ} {a : System m}, Inputs a g → Covers g v → descending v = true →
    a.F (grid l) ≤ (w l:ℝ) → ∀ i ∈ Finset.Icc l r, a.F (grid i) ≤ (w i:ℝ)

variable {g : ℚ} {v w : Vertices} {i j k : ℕ}

theorem Advance.join (h : Advance g v w i j) (h' : Advance g v w j k)
    (hi : i ≤ j) : Advance g v w i k := by
  intro m a ha hv hd h₀ t ht
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp ht
  have H := h ha hv hd h₀
  rcases le_total t j with h₁|h₁
  · exact H t (Finset.mem_Icc.mpr ⟨hl,h₁⟩)
  · exact h' ha hv hd (H j (Finset.mem_Icc.mpr ⟨hi,le_rfl⟩)) t
      (Finset.mem_Icc.mpr ⟨h₁,hr⟩)

def move (g : ℚ) (v w : Vertices) (i : ℕ) (n : Node) (d : ℚ) : Bool :=
  n.dataOK g v &&
  decide (i < 99 ∧ n.y = ((i:ℚ)+1)/100 ∧ min (min (v (i+1)) (w i)) (g/(1-g*d)) ≤ w (i+1))

theorem advance {n : Node} {d : ℚ} {p : Point} {pieces : List (Point × Support)}
    (hc : n.check d p pieces = true) (hm : move g v w i n d = true) :
    Advance g v w i (i+1) := by
  simp only [move,Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨he,hi,hy,hstep⟩ := hm
  intro m a ha hv hd h₀ t ht
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp ht
  rcases (show t = i ∨ t = i+1 by omega) with rfl|rfl
  · exact h₀
  have hu := upper hv ha hd
  obtain ⟨h₁,h₂,h₃⟩ := Node.data_sound hu ha.2.2.1 he
  have hp := Node.check_sound hu h₁ h₂ h₃ hc
  have gy : (n.y:ℝ) = grid (i+1) := by rw [hy,grid]; push_cast; rfl
  rw [gy,ha.2.2.1] at hp
  have hm' := (Rat.cast_le (K := ℝ)).mpr hstep
  push_cast at hm'
  have hu' : i+1 ≤ 100 := by omega
  have hh := profile_anti ha.1 (grid_mem (by omega : i ≤ 100)) (grid_mem hu')
    (grid_mono (Nat.le_succ i))
  exact (le_min (le_min (hv ha _ hu') (hh.trans h₀)) hp).trans hm'

theorem finish (h : Advance g v w 0 99) (hv : Covers g v)
    (hd : descending v = true) (h₀ : v 0 ≤ w 0) (h₁ : g ≤ w 100) : Covers g w := by
  intro m a ha j hj
  rcases hj.eq_or_lt with rfl|hj
  · rw [grid_end,profile_end ha.1,ha.2.2.1]
    exact Rat.cast_le.mpr h₁
  exact h ha hv hd ((hv ha 0 (by decide)).trans (Rat.cast_le.mpr h₀)) j
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩)

end Sharp.Windows.Strip.Exact
