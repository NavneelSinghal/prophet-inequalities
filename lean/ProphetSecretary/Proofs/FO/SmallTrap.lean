module

public import ProphetSecretary.Proofs.FO.SmallSlack
import ProphetSecretary.Proofs.FO.Quadrature

/-! Convex interpolation on the u grid and the large slack estimate from
free-order.tex:2008–2015, 2035–2042. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small

variable {n : ℕ} {a : Fin n → ℝ} {X : Family n} {c : ℝ}

lemma W_convex (hX : Regular X) (ha : Speeds a) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (W X a) := by
  refine ⟨convex_Icc 0 1,?_⟩
  intro u hu v hv s t hs ht h
  have hh := (convex_Icc (0:ℝ) 1) hu hv hs ht h
  rw [W_at hh]
  simp only [smul_eq_mul]
  apply ciSup_le
  intro z
  have hz : 0 < z.val := z.property
  have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hz).mp (W_trial hX ha hu hz)) hs
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hz).mp (W_trial hX ha hv hz)) ht
  rw [div_le_iff₀ hz]
  linarith only [h₁,h₂, congrArg (fun x => x*T X a z) h]

lemma W_area (hX : Regular X) (ha : Speeds a) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u < v) :
    2 * (∫ x in u..v, W X a x) ≤ (v-u)*(W X a u + W X a v) := by
  have hi : IntervalIntegrable (W X a) volume u v := (W_anti hX ha).intervalIntegrable
  have hj : IntervalIntegrable (fun x => W X a (u+v-x)) volume u v := by
    have hm : Monotone (fun x => W X a (u+v-x)) :=
      fun x y h => (W_anti hX ha) (sub_le_sub_left h _)
    exact hm.intervalIntegrable
  have hh := intervalIntegral.integral_mono_on h.le (hi.add hj) intervalIntegrable_const
    (fun x hx => (Quad.reflected hu hv h hx (W_convex hX ha)).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left] at hh
  rwa [two_mul]

lemma area (hX : Regular X) (ha : Speeds a) (hc : c ∈ Ico (0:ℝ) 1) {u v w w' : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u < v)
    (hw : W X a u ≤ w) (hw' : W X a v ≤ w') :
    (∫ x in u..v, cap X a c x) ≤ (v-u)*(w+w')/(2*(1-c*v)) := by
  have hp := sub_pos.mpr ((mul_le_of_le_one_right hc.1 hv.2).trans_lt hc.2)
  have hi := (cap_int hX ha hc).mono_set (show uIcc u v ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le h.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu.1 hv.2)
  have hj : IntervalIntegrable (W X a) volume u v := (W_anti hX ha).intervalIntegrable
  calc
    _ ≤ ∫ x in u..v, W X a x / (1-c*v) := by
      apply intervalIntegral.integral_mono_on h.le hi (hj.div_const _)
      intro x hx
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩
      rw [cap_at hx']
      exact div_le_div_of_nonneg_left (W_mem hX ha hx').1 hp
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 hc.1) _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_div, div_le_div_iff₀ hp (by positivity)]
      have hh := (W_area hX ha hu hv h).trans (mul_le_mul_of_nonneg_left
        (add_le_add hw hw') (sub_nonneg.mpr h.le))
      linarith only [mul_le_mul_of_nonneg_right hh hp.le]

def trap (m : ℕ) (u w : ℕ → ℝ) (c : ℝ) :=
  ∑ i ∈ Finset.range m,
    (u (i+1)-u i)*(w i+w (i+1))/(2*(1-c*u (i+1)))

lemma B_bound (hX : Regular X) (ha : Speeds a) (hc : c ∈ Ico (0:ℝ) 1)
    {m : ℕ} {u w : ℕ → ℝ} (h0 : u 0 = 0) (hm : u m = 1)
    (hu : StrictMonoOn u (Iic m)) (hw : ∀ i ≤ m, W X a (u i) ≤ w i) :
    B X a c ≤ trap m u w c := by
  have h (i : ℕ) (hi : i ≤ m) : u i ∈ Icc (0:ℝ) 1 :=
    ⟨h0.symm.trans_le (hu.monotoneOn (Nat.zero_le m) hi (Nat.zero_le i)),
      (hu.monotoneOn hi (mem_Iic.mpr le_rfl) hi).trans_eq hm⟩
  have hh (i : ℕ) (hi : i < m) : u i < u (i+1) := hu hi.le hi (Nat.lt_succ_self _)
  have hi (i : ℕ) (hi : i < m) : IntervalIntegrable (cap X a c) volume (u i) (u (i+1)) := by
    apply (cap_int hX ha hc).mono_set
    rw [uIcc_of_le (hh i hi).le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (h i hi.le).1 (h (i+1) hi).2
  rw [B,← h0,← hm,← intervalIntegral.sum_integral_adjacent_intervals hi]
  apply Finset.sum_le_sum
  intro i hi
  have hx := Finset.mem_range.mp hi
  exact area hX ha hc (h i hx.le) (h (i+1) hx) (hh i hx) (hw i hx.le) (hw (i+1) hx)

lemma B_large (hX : Regular X) (ha : Speeds a) (hc : c ∈ Ico (0:ℝ) 1) :
    B X a c ≤ 1/(2*(1-c)) := by
  have hu : W X a 0 ≤ 1 := by simpa using
    (W_mem hX ha (left_mem_Icc.mpr zero_le_one)).2
  have hv : W X a 1 ≤ 0 := by simpa using
    (W_mem hX ha (right_mem_Icc.mpr zero_le_one)).2
  simpa [B] using area hX ha hc (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hu hv

end Sharp.FO.Small
