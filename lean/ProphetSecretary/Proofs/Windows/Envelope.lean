module

public import ProphetSecretary.Proofs.Windows.Covariance

/-! Upper and lower area comparisons of win.tex:352–374. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

def rate (g y : ℝ) (U : Fn) := max g ((1 - ∫ v in (0:ℝ)..y, U v)/(1-y))
def gap (g y : ℝ) (U Uc : Fn) (t : ℝ) :=
  max (g*(y-t)) ((∫ v in t..y, Uc v) - ((∫ v in (0:ℝ)..1, U v)-1))

structure Envelope (y b : ℝ) (E : Fn) : Prop where
  height : y ∈ Ioo (0:ℝ) 1
  rate_pos : 0 < b
  rate_le : b ≤ 1
  rate_lower : 2.4 - 1 < 2*b
  cont : ContinuousOn E (Icc 0 y)
  top : E 0 ≤ 1
  endpoint : E y = 0
  nonneg : ∀ t ∈ Icc 0 y, 0 ≤ E t
  anti : AntitoneOn E (Icc 0 y)
  slope : ∀ t ∈ Icc 0 y, ∀ v ∈ Icc t y, E t - E v ≤ 2.4*(v-t)
  chord : ∀ t ∈ Icc 0 y, y * E t ≤ (y-t) * E 0

lemma weighted {f : Fn} {t y : ℝ} (h : AntitoneOn f unit)
    (ht : 0 ≤ t) (hty : t ≤ y) (hy : y ≤ 1) :
    y * (∫ v in (0:ℝ)..t, f v) ≥ t * (∫ v in (0:ℝ)..y, f v) := by
  have ht' : t ∈ unit := ⟨ht,hty.trans hy⟩
  have hi : IntervalIntegrable f volume 0 t :=
    (h.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Icc le_rfl ht'.2)).intervalIntegrable
  have hj : IntervalIntegrable f volume t y :=
    (h.mono (by rw [uIcc_of_le hty]; exact Icc_subset_Icc ht hy)).intervalIntegrable
  have h1 := intervalIntegral.integral_mono_on ht intervalIntegrable_const hi
    (fun v hv => h ⟨hv.1,hv.2.trans ht'.2⟩ ht' hv.2)
  have h2 := intervalIntegral.integral_mono_on hty hj intervalIntegrable_const
    (fun v hv => h ht' ⟨ht.trans hv.1,hv.2.trans hy⟩ hv.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hty),
    mul_le_mul_of_nonneg_left h2 ht]

variable {n : ℕ} {A : System n} {U Uc : Fn} {y : ℝ}

structure Upper (A : System n) (U Uc : Fn) : Prop where
  base : A.base
  time : 1 < A.time 1
  large : 2.4 - 1 < 2*A.g
  anti : AntitoneOn U unit
  anti_c : AntitoneOn Uc unit
  bounds : ∀ y ∈ unit, A.F y ≤ U y ∧ Uc y ∈ Icc A.g (min (U y) 2.4)

lemma integral_unit {f : Fn} (h : AntitoneOn f unit) {x z : ℝ}
    (hx : x ∈ unit) (hz : z ∈ unit) : IntervalIntegrable f volume x z :=
  (h.mono (uIcc_subset_Icc hx hz)).intervalIntegrable

namespace Upper
variable (h : Upper A U Uc)
include h

lemma dominates {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    A.time b - A.time a ≤ ∫ v in a..b, U v := by
  rw [← time_integral h.base ha hab hb]
  have hs : Icc a b ⊆ unit := Icc_subset_Icc ha hb
  exact intervalIntegral.integral_mono_on hab
    (((F_cont h.base).mono (by rwa [uIcc_of_le hab])).intervalIntegrable)
    (integral_unit h.anti ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩) (fun v hv => (h.bounds v (hs hv)).1)

lemma total : 1 < ∫ v in (0:ℝ)..1, U v := by
  have he := h.dominates le_rfl zero_le_one le_rfl
  rw [time_zero h.base, sub_zero] at he
  exact h.time.trans_le he

lemma rate_bound (hy : y ∈ Ioo (0:ℝ) 1) :
    rate A.g y U * (1-y) ≤ A.time 1 - A.time y := by
  unfold rate
  rw [max_mul_of_nonneg _ _ (sub_nonneg.mpr hy.2.le), div_mul_cancel₀ _ (sub_pos.mpr hy.2).ne']
  have hi := h.dominates le_rfl hy.1.le hy.2.le
  rw [time_zero h.base, sub_zero] at hi
  refine max_le ?_ (sub_le_sub h.time.le hi)
  rw [← time_integral h.base hy.1.le hy.2.le le_rfl, mul_comm]
  have hf := (F_cont h.base).mono (show uIcc y 1 ⊆ unit by
    rw [uIcc_of_le hy.2.le]; exact Icc_subset_Icc hy.1.le le_rfl)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hy.2.le intervalIntegrable_const
      (hf.intervalIntegrable (μ := volume)) (fun v hv => F_lower h.base ⟨hy.1.le.trans hv.1,hv.2⟩)

lemma gap_bound (hy : y ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc 0 y) :
    gap A.g y U Uc t ≤ A.time y - A.time t := by
  have ht' : t ∈ unit := ⟨ht.1,ht.2.trans hy.2.le⟩
  have h0 : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
  have hy' := Ioo_subset_Icc_self hy
  apply max_le
  · rw [← time_integral h.base ht.1 ht.2 hy.2.le, mul_comm]
    have hf := (F_cont h.base).mono (show uIcc t y ⊆ unit by
      rw [uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 hy.2.le)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on ht.2 intervalIntegrable_const
        (hf.intervalIntegrable (μ := volume)) (fun v hv => F_lower h.base ⟨ht.1.trans hv.1,hv.2.trans hy.2.le⟩)
  · have hlt := h.dominates le_rfl ht.1 ht'.2
    rw [time_zero h.base, sub_zero] at hlt
    have hmid := intervalIntegral.integral_mono_on ht.2 (integral_unit h.anti_c ht' hy')
      (integral_unit h.anti ht' hy') (fun v hv => (h.bounds v
        ⟨ht.1.trans hv.1,hv.2.trans hy.2.le⟩).2.2.trans (min_le_left _ _))
    rw [← intervalIntegral.integral_add_adjacent_intervals (integral_unit h.anti h0 hy')
        (integral_unit h.anti hy' h1),
      ← intervalIntegral.integral_add_adjacent_intervals (integral_unit h.anti h0 ht')
        (integral_unit h.anti ht' hy')]
    linarith only [h.time, h.dominates hy.1.le hy.2.le le_rfl, hmid, hlt]

lemma envelope (hy : y ∈ Ioo (0:ℝ) 1) :
    Envelope y (rate A.g y U) (gap A.g y U Uc) := by
  have hg := (regular h.base).hg
  have hy' := Ioo_subset_Icc_self hy
  have h0 : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
  have sub : Icc 0 y ⊆ unit := Icc_subset_Icc le_rfl hy.2.le
  let ε := (∫ v in (0:ℝ)..1, U v)-1
  have hp : 0 ≤ ε := sub_nonneg.mpr h.total.le
  refine ⟨hy, hg.1.trans_le (le_max_left _ _), max_le hg.2.le ?_,
    h.large.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (sub_pos.mpr hy.2), one_mul]
    have hh := weighted h.anti hy.1.le hy.2.le le_rfl
    linarith only [hh, mul_le_mul_of_nonneg_left h.total.le hy.1.le]
  · have hi := (integral_unit h.anti_c h0 hy').absolutelyContinuousOnInterval_intervalIntegral
      (c := y) (by simp)
    have hc := hi.neg.continuousOn
    rw [uIcc_of_le hy.1.le] at hc
    exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id )).sup
      ((show ContinuousOn (fun t => ∫ v in t..y, Uc v) (Icc 0 y) by
        simpa [intervalIntegral.integral_symm y] using hc).sub continuousOn_const)
  · apply max_le
    · rw [sub_zero]
      exact (mul_le_of_le_one_left hy.1.le hg.2.le).trans hy.2.le
    have hle := intervalIntegral.integral_mono_on hy.1.le (integral_unit h.anti_c h0 hy')
      (integral_unit h.anti h0 hy') (fun v hv => (h.bounds v (sub hv)).2.2.trans (min_le_left _ _))
    have hu := intervalIntegral.integral_nonneg (μ := volume) hy.2.le
      (f := U) (fun v hv => hg.1.le.trans ((F_lower h.base
        ⟨hy.1.le.trans hv.1,hv.2⟩).trans (h.bounds v ⟨hy.1.le.trans hv.1,hv.2⟩).1))
    rw [← intervalIntegral.integral_add_adjacent_intervals (integral_unit h.anti h0 hy')
      (integral_unit h.anti hy' h1)]
    linarith
  · simp [gap, h.total.le]
  · exact fun t ht => (mul_nonneg hg.1.le (sub_nonneg.mpr ht.2)).trans (le_max_left _ _)
  · intro t ht v hv htv
    apply max_le_max (mul_le_mul_of_nonneg_left (sub_le_sub_left htv _) hg.1.le)
    apply sub_le_sub_right
    rw [← intervalIntegral.integral_add_adjacent_intervals (integral_unit h.anti_c (sub ht) (sub hv))
      (integral_unit h.anti_c (sub hv) hy')]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg htv
      (fun x hx => hg.1.le.trans (h.bounds x (sub ⟨ht.1.trans hx.1,hx.2.trans hv.2⟩)).2.1))
  · intro t ht v hv
    have hv' := sub (show v ∈ Icc 0 y from ⟨ht.1.trans hv.1,hv.2⟩)
    rw [sub_le_iff_le_add, gap, gap]
    apply max_le
    · linarith only [le_max_left (A.g*(y-v)) ((∫ x in v..y, Uc x)-ε),
        mul_le_mul_of_nonneg_right (show A.g ≤ 2.4 by linarith [hg.2]) (sub_nonneg.mpr hv.1)]
    · have hle := intervalIntegral.integral_mono_on hv.1 (integral_unit h.anti_c (sub ht) hv')
        intervalIntegrable_const (fun x hx => (h.bounds x
          ⟨ht.1.trans hx.1,hx.2.trans hv'.2⟩).2.2.trans (min_le_right _ _))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (integral_unit h.anti_c (sub ht) hv') (integral_unit h.anti_c hv' hy')]
      linarith only [hle, le_max_right (A.g*(y-v)) ((∫ x in v..y, Uc x)-ε)]
  · intro t ht
    have hleft := mul_le_mul_of_nonneg_left
      (le_max_left (A.g*(y-0)) ((∫ x in (0:ℝ)..y, Uc x)-ε)) (sub_nonneg.mpr ht.2)
    have hright := mul_le_mul_of_nonneg_left
      (le_max_right (A.g*(y-0)) ((∫ x in (0:ℝ)..y, Uc x)-ε)) (sub_nonneg.mpr ht.2)
    rw [gap, gap, mul_max_of_nonneg _ _ hy.1.le]
    apply max_le
    · linarith only [hleft]
    · have he := intervalIntegral.integral_add_adjacent_intervals
        (integral_unit h.anti_c h0 (sub ht)) (integral_unit h.anti_c (sub ht) hy')
      linarith only [hright, mul_nonneg ht.1 hp, weighted h.anti_c ht.1 ht.2 hy.2.le,
        congrArg (fun u => y*u) he]

end Upper
end Sharp.Windows.Profile
