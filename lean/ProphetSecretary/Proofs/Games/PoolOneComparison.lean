module

public import ProphetSecretary.Proofs.Games.FlowRight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar comparison with the singular deletion rate n/t. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Pool
open Game Flow

/-- Multiply the positive part of the excess by t^n. This vanishes at zero
for every nonempty set of pending labels. -/
theorem compare {D d : ℝ → ℝ} {n : ℕ} (hc : ContinuousOn D (Icc 0 1))
    (h0 : n = 0 → D 0 ≤ 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt D (d t) t)
    (hle : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ D t → d t ≤ -((n:ℝ)*(D t/t)))
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : D s ≤ 0 := by
  let f (t : ℝ) := t^n*pos (D t)
  have hf : ContinuousOn f (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow _).mul (hc.sup continuousOn_const)
  have hf0 : f 0 = 0 := by
    by_cases hn : n = 0
    · simp [f,pos,max_eq_right (h0 hn)]
    · simp [f,hn]
  have hdf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ∃ y, HasDerivWithinAt f y (Ici t) t ∧ y ≤ 0 := by
    obtain ⟨y,hy,he⟩ := pos_right (hd t ht)
    refine ⟨_,(((hasDerivAt_id' t).fun_pow n).hasDerivWithinAt.fun_mul hy),?_⟩
    rcases he with ⟨rfl,hn⟩|⟨rfl,hp⟩
    · simp [pos,max_eq_right hn]
    rw [pos,max_eq_left hp]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle t ht hp)
      (pow_nonneg ht.1.le _))) (le_of_eq ?_)
    have ht0 := ht.1
    by_cases hn : n = 0
    · simp [hn]
    rw [← pow_sub_one_mul hn t]
    field_simp
    ring
  have ha (a : ℝ) (ha : a ∈ Ioc (0:ℝ) s) : f s ≤ f a := by
    have hsub : Icc a s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1.le hs.2
    refine image_le_of_liminf_slope_right_le_deriv_boundary (hf.mono hsub)
      (B := fun _ => f a) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr ha.2)
    intro t ht r hr
    obtain ⟨y,hy,hy'⟩ := hdf t ⟨ha.1.trans_le ht.1,ht.2.trans_le hs.2⟩
    exact hy.liminf_right_slope_le (hy'.trans_lt hr)
  have hz : (0:ℝ) ∈ closure (Ioc (0:ℝ) s) := by
    rw [closure_Ioc hs.1.ne]
    exact left_mem_Icc.mpr hs.1.le
  have hub : f s ≤ f 0 := continuousWithinAt_const.closure_le hz
    ((hf 0 (left_mem_Icc.mpr zero_le_one)).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))) ha
  rw [hf0] at hub
  refine (le_max_left (D s) 0).trans (le_of_mul_le_mul_left ?_ (pow_pos hs.1 n))
  rwa [mul_zero]

end Sharp.PS.Pool
