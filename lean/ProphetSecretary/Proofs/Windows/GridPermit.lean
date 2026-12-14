module

public import ProphetSecretary.Proofs.Windows.GridRound

/-! Allowed rounding choices and the supporting line for the tail integral. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Grid
open Variation

variable {a : Test} {D : Bool} {ρ Y w z : Fn} {q t x y b c : ℝ} {i j k : ℕ}

lemma h_mono (hx : 0 ≤ x) (hxy : x ≤ y) : h x ≤ h y := by
  apply max_le_max (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have hy := hx.trans hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma h_nonneg (hx : 0 ≤ x) : 0 ≤ h x :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.150) hx).trans (le_max_left _ _)

lemma cap_linear (h : MonotoneOn w unit) (hx : x ∈ unit) (hy : y ∈ unit) :
    (∫ t in y..1, w t) ≤ (∫ t in x..1, w t) + w x*(x-y) := by
  have int (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) :
      IntervalIntegrable w volume r s :=
    (h.mono (by rw [uIcc_of_le hrs]; exact Icc_subset_Icc hr hs)).intervalIntegrable
  rcases le_total y x with hxy|hxy
  · have hi := int _ _ hy.1 hxy hx.2
    have H := intervalIntegral.integral_mono_on hxy hi (intervalIntegrable_const (c := w x))
      (fun z hz => h ⟨hy.1.trans hz.1,hz.2.trans hx.2⟩ hx hz.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    rw [← intervalIntegral.integral_add_adjacent_intervals hi (int _ _ hx.1 hx.2 le_rfl)]
    linarith
  · have hi := int _ _ hx.1 hxy hy.2
    have H := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c := w x)) hi
      (fun z hz => h hx ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩ hz.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    rw [← intervalIntegral.integral_add_adjacent_intervals hi (int _ _ hy.1 hy.2 le_rfl)]
    linarith

namespace Valid
variable (v : Valid a)
include v

lemma Z_mono : MonotoneOn a.p.Z unit := v.hp.2.2.2.2.2.2.2.1

lemma Z_mul (hx : x ∈ unit) : MonotoneOn (fun z => a.p.Z (x*z)) unit :=
  fun _ hu _ hw huw => v.Z_mono (mul_unit hx hu) (mul_unit hx hw)
    (mul_le_mul_of_nonneg_left huw hx.1)

lemma J_mono (hx : x ∈ unit) (hy : y ∈ unit) (hxy : x ≤ y) (hb : b ∈ unit) :
    J a x b ≤ J a y b := by
  have sub : uIcc (1-b) 1 ⊆ unit := by
    rw [uIcc_of_le (one_sub hb).2]; exact sub_unit hb
  refine intervalIntegral.integral_mono_on (one_sub hb).2
    (((v.Z_mul hx).mono sub).intervalIntegrable) (((v.Z_mul hy).mono sub).intervalIntegrable) ?_
  intro z hz
  have hu := sub_unit hb hz
  exact v.Z_mono (mul_unit hx hu) (mul_unit hy hu) (mul_le_mul_of_nonneg_right hxy hu.1)

lemma J_bound (hx : x ∈ unit) (hy : y ∈ unit) (hxy : x ≤ y)
    (hb : b ∈ unit) (hc : c ∈ unit) :
    J a x c ≤ J a y b + a.p.Z (y*(1-b))*(c-b) := by
  have H := cap_linear (v.Z_mul hy) (one_sub hb) (one_sub hc)
  rw [show 1-b-(1-c) = c-b by ring] at H
  exact (v.J_mono hx hy hxy hc).trans H

end Valid

namespace Input
variable (h : Input a D ρ Y q)
include h

lemma permit (hi : i < a.m) (hx : Good a D q ρ i x) (ht : t ∈ Ioo (0:ℝ) 1) :
    a.permit D i (idx a (ρ x) t) := by
  have hu := h.interior hi hx
  have hp := h.prob hu
  have hh := (h.hlow hi).2.trans (h_mono (h.t_unit hi.le).1 hx.1.1.le)
  have hc := hx.2
  refine ⟨(idx_mono a t hp.2).trans_eq (idx_one a ht),?_⟩
  cases D with
  | false =>
    change ρ x ≤ 1 - max q (Windows.h x) at hc
    exact idx_ceiling a hp (hc.trans (sub_le_sub_left (max_le_max h.hq.1 hh) _)) ht
  | true =>
    change (x < q → ρ x = 1) ∧ (q < x → ρ x ≤ 1-max (a.β*q) (Windows.h x)) at hc
    constructor
    · intro he
      rw [hc.1 (hx.1.2.trans_le (he.trans h.hq.1)),idx_one a ht]
    · intro he
      have hq := (h.hq.2.trans he).trans_lt hx.1.1
      refine idx_ceiling a hp ((hc.2 hq).trans (sub_le_sub_left
        (max_le ?_ (hh.trans (le_max_right _ _))) _)) ht
      rcases le_total 0 a.β with hb|hb
      · exact h.pmin.2.trans ((mul_le_mul_of_nonneg_left h.hq.1 hb).trans (le_max_left _ _))
      · exact h.pmin.2.trans ((mul_nonpos_of_nonpos_of_nonneg hb h.hq₀.1).trans
          ((h_nonneg hu.1).trans (le_max_right _ _)))

lemma ordered (hi : i < a.m) (hj : j < a.m) (hij : j < i)
    (hx : Good a D q ρ i x) (hy : Good a D q ρ j y) : ρ x ≤ ρ y :=
  h.anti (h.interior hj hy) (h.interior hi hx)
    (hy.1.2.le.trans ((h.t_mono.monotone hij).trans hx.1.1.le))

lemma allowed {s : ℕ → ℝ} (hs : ∀ i < a.m, Good a D q ρ i (s i))
    (ht : t ∈ Ioo (0:ℝ) 1) : a.allowed D (fun i => idx a (ρ (s i)) t) := by
  refine ⟨?_,fun i hi => h.permit hi (hs i hi) ht⟩
  intro i hi j hj hij
  rcases hij.eq_or_lt with rfl|hij'
  · exact le_rfl
  · exact idx_mono _ _ (h.ordered hj hi hij' (hs _ hj) (hs _ hi))

lemma valid_round (hi : i < a.m) (hx : Good a D q ρ i x) (ht : t ∈ Ioo (0:ℝ) 1)
    (hn : idx a (ρ x) t ≠ 0) :
    K a.p a.p.L (ρ x) (Y x) ≤ a.upperK i (idx a (ρ x) t) ∧
      a.lowerL i (idx a (ρ x) t) ∈ Icc 0 (a.p.L (Y x)) := by
  have hu := h.interior hi hx
  exact (h.valid.2.2.2.2.2.2.2.2.2.2 i hi).2.2 _
    (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,(h.permit hi hx ht).1⟩)
    _ (Ioo_subset_Icc_self hx.1) _ ⟨h.idx_lower (h.prob hu) ht,(h.prob hu).2⟩ _ (h.feas x hu)

end Input
end Sharp.Windows.Grid
