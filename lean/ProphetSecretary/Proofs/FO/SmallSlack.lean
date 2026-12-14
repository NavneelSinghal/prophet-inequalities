module

public import ProphetSecretary.Proofs.FO.SmallParts
public import ProphetSecretary.Proofs.FO.PrefixLoss

/-! Equation (identityloss) and the bin test in free-order.tex:892–923, 969–976. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small
open Loss
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}
variable {r z : Grid} {A : ℕ → ℕ → ℝ}

def mass (r : Grid) (i : ℕ) :=
  kernelP root (stop r (i+1)) - kernelP root (stop r i)

def full (r z : Grid) (A : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range (r.m+1), prefixMax A i z.m * mass r i

lemma z_int (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (r : Grid) (i : ℕ) :
    IntervalIntegrable (fun t => (kernelP root t)^2 * Z X a t)
      volume (stop r i) (stop r (i+1)) := by
  have h₁ := dual_anti (F := curve X a) (fun _ hx => curve_le hX ha hx.le)
  have h₂ := dual_anti lim_le
  have hz : IntervalIntegrable (Z X a) volume (stop r i) (stop r (i+1)) :=
    (((h₁.mono (stop_subset r i)).intervalIntegrable.sub
      (h₂.mono (stop_subset r i)).intervalIntegrable).div_const _)
  exact hz.continuousOn_mul (((kernel_cont hg).pow 2).mono (stop_subset r i))

lemma row_gap (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (r z : Grid) (A : ℕ → ℕ → ℝ) (i : ℕ) (hi : i ≤ r.m) :
    (∫ t in stop r i..stop r (i+1), gap X a r z A t) +
    (∫ t in stop r i..stop r (i+1), (kernelP root t)^2 * Z X a t) =
    prefixMax A i z.m * mass r i := by
  have h := stop_mono r (Nat.le_succ i)
  rw [← intervalIntegral.integral_add (row_int hX ha hg r z A i hi) (z_int hX ha hg r i),
    mass, ← kernel_primitive hg h (stop_mem r _).1 (stop_mem r _).2,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [gap,row_on hi ht]
  ring

lemma identityloss (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (hJ : J root = 1) (r z : Grid) (A : ℕ → ℕ → ℝ) :
    (U X root a - 1)/q a = full r z A - slack X a r z A := by
  have he := Finset.sum_congr (s₁ := Finset.range (r.m+1)) rfl (fun i hi =>
    row_gap hX ha hg r z A i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [Finset.sum_add_distrib,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun i hi => row_int hX ha hg r z A i (Nat.le_of_lt_succ hi)),
    intervalIntegral.sum_integral_adjacent_intervals (fun i _ => z_int hX ha hg r i),
    show stop r 0 = 0 by simp [stop,r.start,t₀],
    show stop r (r.m+1) = 1 by simp [stop],
    ← aggregate hX ha hg hJ] at he
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)

lemma slack_nonneg (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (hq : q a ≤ 0.01) (hA : CellBound r z A) : 0 ≤ slack X a r z A := by
  let f := fun i => ∫ t in stop r i..stop r (i+1), gap X a r z A t
  have he : ∑ i ∈ Finset.range (r.m+1), f i = slack X a r z A := by
    unfold f
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun i hi => row_int hX ha hg r z A i (Nat.le_of_lt_succ hi)),
      show stop r 0 = 0 by simp [stop,r.start,t₀],
      show stop r (r.m+1) = 1 by simp [stop]]
    rfl
  rw [← he]
  apply Finset.sum_nonneg
  intro i hi
  have h := row_bound hX ha hg hq hA (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) le_rfl
    (fun h => (lt_irrefl _ h).elim)
  rw [sub_self,zero_mul] at h
  exact h

def ColumnBound (r z : Grid) (A : ℕ → ℕ → ℝ) (j : ℕ) (e b : ℝ) :=
  1 ≤ b ∨ ∃ k < r.m, t₀ (r.x (k+1)) ≤ b ∧
    e < ∑ i ∈ Finset.range (k+1), (prefixMax A i z.m - prefixMax A i j) *
      (kernelP root (t₀ (r.x (i+1))) - kernelP root (t₀ (r.x i)))

lemma column (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (hq : q a ≤ 0.01) (hA : CellBound r z A)
    {j : ℕ} (hj : j ≤ z.m) {y : ℝ} (hy : y ∈ z.cell j) {e b : ℝ}
    (he : slack X a r z A ≤ e) (hb : ColumnBound r z A j e b) : T X a y ≤ b := by
  rcases hb with hb | ⟨k,hk,hb,hl⟩
  · exact (Arrival.T_le_one hX ha ((x_nonneg hj).trans hy.1)).trans hb
  by_contra! h
  exact (hl.trans_le (prefix_loss hX ha hg hq hA hk hj hy (hb.trans h.le))).not_ge he

end Sharp.FO.Small
