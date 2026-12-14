module

public import ProphetSecretary.Proofs.FO.SmallBins

/-! Dispersed speeds from the finite assertions in free-order.tex:1953–2042.
The finite data do not depend on the input family, speeds or number of offers. -/
@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Small
open Loss
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}
variable {r z : Grid} {A : ℕ → ℕ → ℝ} {m : ℕ}

structure Certified (r z : Grid) (A : ℕ → ℕ → ℝ) (m : ℕ) : Prop where
  cell : CellBound r z A
  integral : full r z A ≤ 0.21548271207093034812
  columns : 0 < z.m
  bins : 0 < m
  finite : ∀ k < m, ∃ w : ℕ → ℝ,
    (∀ i ≤ m, Node r z A (edge m (k+1)) (node m i) (w i)) ∧
    ∀ y ∈ ({0,0.1} : Set ℝ), 0.21548271207093034812 - edge m k +
      score (trap m (node m) w (0.74544034*1.45*y)) y ≤ -0.00056

lemma endpoint (hX : Regular X) (ha : Speeds a) (hq : q a ≤ 0.01)
    (hg : root ∈ Ioo (0:ℝ) 0.74544034) (hc : Certified r z A m)
    {y : ℝ} (hy : y ∈ ({0,0.1} : Set ℝ)) :
    full r z A - slack X a r z A + correction X root a y ≤ -0.00056 := by
  have hg' : root ∈ Ioo (0:ℝ) 1 := ⟨hg.1,by linarith [hg.2]⟩
  have hy' : y ∈ Icc (0:ℝ) 0.1 := by
    rcases (show y = 0 ∨ y = 0.1 from hy) with rfl | rfl <;> constructor <;> norm_num
  have hd := scaled (show (0.74544034:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num) hy'
  rcases lt_or_ge (slack X a r z A) (4/5) with he | he
  · obtain ⟨k,hk,hk'⟩ := bin_exists hc.bins ⟨slack_nonneg hX ha hg' hq hc.cell,he⟩
    obtain ⟨w,hw,hf⟩ := hc.finite k hk
    have hu := B_bound hX ha hd (node_zero m) (node_last hc.bins)
      ((node_strict hc.bins).strictMonoOn _) (w := w) (fun i hi =>
        node_bound hX ha hg' hq hc.cell hc.columns hk'.2 (node_mem hc.bins hi) (hw i hi))
    exact (add_le_add (sub_le_sub hc.integral hk'.1)
      (by_score hX ha hg hy' hu)).trans (hf y hy)
  · refine (add_le_add (sub_le_sub hc.integral he)
      (by_score hX ha hg hy' (B_large hX ha hd))).trans ?_
    rcases (show y = 0 ∨ y = 0.1 from hy) with rfl | rfl <;> norm_num [score]

theorem dispersed_of_certified (hX : Regular X) (ha : Speeds a) (hq : q a ≤ 0.01)
    (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) (hJ : J root = 1) (hc : Certified r z A m) :
    (∑ i, a i * (load X root a i - 1) / (1 - 1.45*a i)) < -0.0001*q a := by
  have hg' : root ∈ Ioo (0:ℝ) 0.74544034 := ⟨by linarith [hg.1],hg.2⟩
  have hg'' : root ∈ Ioo (0:ℝ) 1 := ⟨hg'.1,by linarith [hg.2]⟩
  rw [← div_lt_iff₀ (q_pos hX ha)]
  refine lt_of_le_of_lt (smallgoal hX ha hg'' hq) (lt_of_le_of_lt ?_
    (show (-0.00056:ℝ) < -0.0001 by norm_num))
  rw [identityloss hX ha hg'' hJ r z A, add_max, max_le_iff]
  exact ⟨endpoint hX ha hq hg' hc (by simp),endpoint hX ha hq hg' hc (by simp)⟩

end Sharp.FO.Small
