module

public import ProphetSecretary.Proofs.Windows.StripAreaData
public import ProphetSecretary.Proofs.Windows.StripSelect
public import ProphetSecretary.Proofs.Windows.StripEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Verify one of the coarse profiles against the split tree. A left or
right decision directly supplies an upper or lower bound at one node.
A chord between any two upper ordinates gives another upper bound. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact
open StripChord

def amount (c : Split) : ℚ := c.height / 10^9
def high (v : Vertices) (j : ℕ) : List Split → ℚ
  | [] => v j
  | c :: cs => if c.upper ∧ c.node = j then min (amount c) (high v j cs) else high v j cs

def low (g : ℚ) (j : ℕ) : List Split → ℚ
  | [] => g
  | c :: cs => if c.upper = false ∧ c.node = j then max (amount c) (low g j cs) else low g j cs

variable {n : ℕ} {a : System n} {v : Vertices} {g : ℚ} {cs : List Split}

theorem split_bounds (ha : Inputs a g) (hv : Covers g v) (hp : Fits a.F cs)
    {j : ℕ} (hj : j ≤ 100) :
    (low g j cs:ℝ) ≤ a.F (grid j) ∧ a.F (grid j) ≤ (high v j cs:ℝ) := by
  induction cs with
  | nil =>
    rw [low,high,← ha.2.2.1]
    exact ⟨Profile.F_lower ha.1 (grid_mem hj),hv ha j hj⟩
  | cons c cs ih =>
    have h := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))
    have hc := hp c (List.mem_cons_self ..)
    rw [low,high]
    constructor
    · split
      · next h' =>
          rw [Rat.cast_max]
          refine max_le ?_ h.1
          simp only [Split.fits,h'.1,h'.2,Bool.false_eq_true,ite_false] at hc
          simpa only [amount,grid,val,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
            Rat.cast_ofNat] using hc
      · exact h.1
    · split
      · next h' =>
          rw [Rat.cast_min]
          refine le_min ?_ h.2
          simp only [Split.fits,h'.1,h'.2,ite_true] at hc
          simpa only [amount,grid,val,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
            Rat.cast_ofNat] using hc
      · exact h.2

def blend (v : Vertices) (cs : List Split) (i j k : ℕ) : ℚ :=
  let u := high v j cs
  let w := high v k cs
  let t := ((i:ℚ)-j)/((k:ℚ)-j)
  u*w/((1-t)*w+t*u)

theorem high_chord (ha : Inputs a g) (hv : Covers g v) (hp : Fits a.F cs)
    {i j k : ℕ} (hj : j ≤ i) (hi : i ≤ k) (hk : k ≤ 100) (hjk : j < k) :
    a.F (grid i) ≤ (blend v cs i j k:ℝ) := by
  have hn : (0:ℝ) < k-(j:ℝ) := sub_pos.mpr (by exact_mod_cast hjk)
  let t := ((i:ℝ)-j)/((k:ℝ)-j)
  have ht : t ∈ unit := by
    exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) hn.le,
      (div_le_one hn).mpr (sub_le_sub (by exact_mod_cast hi) le_rfl)⟩
  have he := chord_upper ha.1 (grid_mem (hj.trans (hi.trans hk))) (grid_mem hk)
    (split_bounds ha hv hp (hj.trans (hi.trans hk))).2 (split_bounds ha hv hp hk).2 ht
  have eg : (1-t)*grid j + t*grid k = grid i := by
    unfold grid
    have eq : t*((k:ℝ)-j) = i-(j:ℝ) := div_mul_cancel₀ _ hn.ne'
    linarith only [eq]
  rw [eg] at he
  unfold blend
  push_cast
  exact he

def coarseOK (g : ℚ) (v : Vertices) (cs : List Split) (L U : ℕ → ℤ)
    (ends : ℕ → ℕ × ℕ) : Bool :=
  (List.range 101).all fun i =>
    let j := (ends i).1
    let k := (ends i).2
    decide ((L i:ℚ)/S ≤ low g i cs ∧
      (high v i cs ≤ (U i:ℚ)/S ∨ (j ≤ i ∧ i ≤ k ∧ k ≤ 100 ∧ j < k ∧
        blend v cs i j k ≤ (U i:ℚ)/S)))

theorem coarse_sound (ha : Inputs a g) (hv : Covers g v) (hp : Fits a.F cs)
    {L U : ℕ → ℤ} {ends : ℕ → ℕ × ℕ} (h : coarseOK g v cs L U ends = true) :
    Coarse a L U := by
  have eq (j : ℕ) : (↑(40*j:ℕ):ℝ)/4000 = grid j := by unfold grid; push_cast; ring
  simp only [coarseOK,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  refine ⟨ha.1,ha.2.1,?_,?_⟩
  · intro j hj
    rw [eq]
    refine le_trans ?_ (split_bounds ha hv hp hj).1
    have he := (Rat.cast_le (K := ℝ)).mpr (h j (by omega)).1
    push_cast at he
    exact he
  · intro i hi
    rw [eq]
    rcases (h i (by omega)).2 with hc|⟨hj,hi',hk,hjk,hc⟩
    · have he := (Rat.cast_le (K := ℝ)).mpr hc
      push_cast at he
      exact (split_bounds ha hv hp hi).2.trans he
    · have he := (Rat.cast_le (K := ℝ)).mpr hc
      push_cast at he
      exact (high_chord ha hv hp hj hi' hk hjk).trans he

end Sharp.Windows.Strip.Exact
