module

public import ProphetSecretary.Proofs.FO.PrefixGrid

/-! Row integration for the prefix-loss bound in free-order.tex:907–923. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Loss
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}

def gap (X : Family n) (a : Fin n → ℝ) (r z : Grid) (A : ℕ → ℕ → ℝ) (t : ℝ) :=
  (kernelP root t)^2 * (prefixMax A (row r t) z.m - Z X a t)

lemma stop_subset (r : Grid) (i : ℕ) :
    uIcc (stop r i) (stop r (i+1)) ⊆ Icc (0:ℝ) 1 := by
  rw [uIcc_of_le (stop_mono r (Nat.le_succ i))]
  exact Icc_subset_Icc (stop_mem r i).1 (stop_mem r (i+1)).2

lemma row_int (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (r z : Grid) (A : ℕ → ℕ → ℝ) (i : ℕ) (hi : i ≤ r.m) :
    IntervalIntegrable (gap X a r z A) volume (stop r i) (stop r (i+1)) := by
  have hc : IntervalIntegrable (fun t => prefixMax A (row r t) z.m)
      volume (stop r i) (stop r (i+1)) := by
    have hu : IntervalIntegrable (fun _ => prefixMax A i z.m)
        volume (stop r i) (stop r (i+1)) := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (stop_mono r (Nat.le_succ i))] at hu ⊢
    apply hu.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [row_on hi ht]
  have hz : IntervalIntegrable (Z X a) volume (stop r i) (stop r (i+1)) := by
    have h₁ := dual_anti (F := curve X a) (fun _ hx => curve_le hX ha hx.le)
    have h₂ := dual_anti lim_le
    exact (((h₁.mono (stop_subset r i)).intervalIntegrable.sub
      (h₂.mono (stop_subset r i)).intervalIntegrable).div_const _)
  exact (hc.sub hz).continuousOn_mul (((kernel_cont hg).pow 2).mono (stop_subset r i))

lemma row_bound (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (hq : q a ≤ 0.01) {r z : Grid} {A : ℕ → ℕ → ℝ} (hA : CellBound r z A)
    {i j : ℕ} (hi : i ≤ r.m) (hj : j ≤ z.m)
    (hcut : j < z.m → ∃ y > 0, y ≤ z.x (j+1) ∧ stop r (i+1) ≤ T X a y) :
    (prefixMax A i z.m - prefixMax A i j) *
      (kernelP root (stop r (i+1)) - kernelP root (stop r i)) ≤
      ∫ t in stop r i..stop r (i+1), gap X a r z A t := by
  have hab := stop_mono r (Nat.le_succ i)
  rw [← kernel_primitive hg hab (stop_mem r _).1 (stop_mem r _).2,
    ← intervalIntegral.integral_const_mul]
  have hh : IntervalIntegrable (fun t => (kernelP root t)^2)
      volume (stop r i) (stop r (i+1)) :=
    (((kernel_cont hg).pow 2).mono (stop_subset r i)).intervalIntegrable
  apply intervalIntegral.integral_mono_on_of_le_Ioo hab (hh.const_mul _)
    (row_int hX ha hg r z A i hi)
  intro t ht
  obtain ⟨s,hs,he,hcell⟩ := row_cell hi ht
  have h := point hX ha hq hA hi hj hs hcell (by
    intro h
    obtain ⟨y,hy,hy',ht'⟩ := hcut h
    exact ⟨y,hy,hy',by rw [he]; exact ht.2.le.trans ht'⟩)
  rw [he] at h
  rw [gap, row_on hi ht, mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (sq_nonneg _)

theorem prefix_loss (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (hq : q a ≤ 0.01) {r z : Grid} {A : ℕ → ℕ → ℝ} (hA : CellBound r z A)
    {k j : ℕ} (hk : k < r.m) (hj : j ≤ z.m) {y : ℝ} (hy : y ∈ z.cell j)
    (ht : t₀ (r.x (k+1)) ≤ T X a y) :
    (∑ i ∈ Finset.range (k+1), (prefixMax A i z.m - prefixMax A i j) *
      (kernelP root (t₀ (r.x (i+1))) - kernelP root (t₀ (r.x i)))) ≤ slack X a r z A := by
  have hy₀ : 0 ≤ y := (x_nonneg hj).trans hy.1
  have hx : 0 < r.x (k+1) := by
    rw [← r.start]
    exact r.inc (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr hk) (Nat.succ_pos k)
  have hy' : 0 < y := by
    have hh := t_strict (mem_Ici.mpr (le_refl 0)) hx.le hx
    rw [show t₀ 0 = 0 by simp [t₀]] at hh
    exact (hh.trans_le ht).trans_le (T_le hX ha hy₀)
  let score := fun i => ∫ t in stop r i..stop r (i+1), gap X a r z A t
  have hs : ∑ i ∈ Finset.range (r.m+1), score i = slack X a r z A := by
    unfold score
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i hi =>
      row_int hX ha hg r z A i (Nat.le_of_lt_succ hi))]
    rw [show stop r 0 = 0 by simp [stop,r.start,t₀],
      show stop r (r.m+1) = 1 by simp [stop]]
    rfl
  rw [← hs]
  apply le_trans (b := ∑ i ∈ Finset.range (k+1), score i)
  · apply Finset.sum_le_sum
    intro i hi
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h' := row_bound hX ha hg hq hA (h.trans hk.le) hj (by
      intro hj'
      refine ⟨y,hy',hy.2 hj',le_trans (stop_mono r (Nat.succ_le_succ h)) ?_⟩
      simpa [stop,show k+1 ≤ r.m from hk] using ht)
    conv_lhs at h' => rw [stop, stop, ite_eq_left (show i+1 ≤ r.m by omega), ite_eq_left (h.trans hk.le)]
    exact h'
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i hi _
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h := row_bound hX ha hg hq hA hi' le_rfl (fun h => (lt_irrefl _ h).elim)
    rw [sub_self,zero_mul] at h
    exact h

end Sharp.FO.Loss
