module

public import ProphetSecretary.Proofs.Windows.StripCoarse
public import ProphetSecretary.Proofs.Windows.StripWeightsGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolating from 100 coarse cells to the 4000 fine cells.
An upward rounding at each fine node preserves the upper bound. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.StripChord
open Strip StripDP Strip.WeightsMesh

variable {n : ℕ} {A : System n} {a : Test} {L U fine : ℕ → ℤ}

def fineOK (U fine : ℕ → ℤ) := (List.range 4001).all fun i =>
  let j := min (i/40) 99
  let k := (i:ℤ)-40*j
  decide ((40-k)*U j + k*U (j+1) ≤ 40*fine i)

private theorem upper_point (ha : A.base) {u v x y t : ℝ} (hx : x ∈ unit)
    (hy : y ∈ unit) (hu : A.F x ≤ u) (hv : A.F y ≤ v) (ht : t ∈ unit) :
    A.F (line t x y) ≤ line t u v := by
  refine (chord_upper ha hx hy hu hv ht).trans ?_
  rw [chord,div_le_iff₀ (den_pos ((F_pos ha hx).trans_le hu) ((F_pos ha hy).trans_le hv) ht)]
  unfold line
  linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (u-v))]

theorem Coarse.upper_node (h : Coarse A L U) (hf : fineOK U fine = true) {i : ℕ}
    (hi : i ≤ 4000) : A.F ((i:ℝ)/4000) ≤ (fine i:ℝ)/S := by
  let j := min (i/40) 99
  let k : ℤ := i-40*(j:ℤ)
  have hj : j < 100 := by unfold j; omega
  have hk : 0 ≤ k ∧ k ≤ 40 := by unfold k j; omega
  have ht : (k:ℝ)/40 ∈ unit := by
    constructor
    · exact div_nonneg (by exact_mod_cast hk.1) (by norm_num)
    · exact (div_le_one (by norm_num : (0:ℝ) < 40)).mpr (by exact_mod_cast hk.2)
  have mem (r : ℕ) (hr : r ≤ 100) : (↑(40*r:ℕ):ℝ)/4000 ∈ unit := by
    rw [show (↑(40*r:ℕ):ℝ)/4000 = Exact.grid r by unfold Exact.grid; push_cast; ring]
    exact Exact.grid_mem hr
  have hm := upper_point h.base (mem j hj.le) (mem (j+1) hj) (h.hi j hj.le) (h.hi (j+1) hj) ht
  have he : line ((k:ℝ)/40) ((↑(40*j:ℕ):ℝ)/4000) ((↑(40*(j+1):ℕ):ℝ)/4000) =
      (i:ℝ)/4000 := by
    unfold line k
    push_cast
    ring
  rw [he] at hm
  have hh : (40-k)*U j + k*U (j+1) ≤ 40*fine i :=
    of_decide_eq_true (List.all_eq_true.mp hf i (List.mem_range.mpr (by omega)))
  have hh' : (40-(k:ℝ))*U j+k*(U (j+1):ℝ) ≤ 40*(fine i:ℝ) := by exact_mod_cast hh
  refine hm.trans ?_
  unfold line S
  push_cast
  linarith only [hh']

theorem Coarse.upper_mesh (h : Coarse A L U) (hf : fineOK U fine = true)
    {f : Fn} (hm : a.m = 4000) (ha : Affine a f)
    (hn : ∀ i ≤ 4000, f (a.t i) = (fine i:ℝ)/S) :
    ∀ x ∈ unit, A.F x ≤ f x := by
  intro x hx
  have hm' : 0 < a.m := by omega
  obtain ⟨i,hi,hl,_⟩ := cell hm' hx
  have hp := sub_pos.mpr (node_mono hm' (Nat.lt_succ_self i))
  let t := (x-a.t i)/(a.t (i+1)-a.t i)
  have ht : t ∈ unit := ⟨div_nonneg (sub_nonneg.mpr hl.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub hl.2 le_rfl)⟩
  have he : line t (a.t i) (a.t (i+1)) = x := by
    have hh : t*(a.t (i+1)-a.t i) = x-a.t i := div_mul_cancel₀ _ hp.ne'
    unfold line
    linarith only [hh]
  have mem (j : ℕ) (hj : j ≤ a.m) : a.t j ∈ unit := by
    exact ⟨(node_zero a).symm.trans_le ((node_mono hm').monotone (Nat.zero_le _)),
      ((node_mono hm').monotone hj).trans_eq (node_end hm')⟩
  have bound (j : ℕ) (hj : j ≤ a.m) : A.F (a.t j) ≤ f (a.t j) := by
    rw [hn _ (by omega),Test.t,hm]
    norm_num only [Nat.cast_ofNat]
    exact h.upper_node hf (by omega)
  rw [← he, ha i hi t ht]
  exact upper_point h.base (mem i hi.le) (mem (i+1) hi) (bound i hi.le) (bound (i+1) hi) ht

end Sharp.Windows.StripChord
