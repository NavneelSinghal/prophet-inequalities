module

public import ProphetSecretary.Proofs.Fixed.LossLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Deterministic threshold facts used in fix.tex:820–905. -/

attribute [local instance] uniform_prob
abbrev unit := Icc (0:ℝ) 1
variable {F : Reduction} {i : ℕ} {x y s z : ℝ}

/-- The last condition is the integrated form of U'' ≥ -λ. -/
structure Shape (F : Reduction) : Prop where
  cont : ContinuousOn F.plan.U unit
  mono : MonotoneOn F.plan.U unit
  spent : MonotoneOn F.plan.v unit
  order : ∀ s ∈ unit, F.plan.v s ≤ F.plan.U s
  bend : ConvexOn ℝ unit (fun s => F.plan.U s + F.l*s^2/2)

theorem one_sub_mem (hs : s ∈ unit) : 1-s ∈ unit :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem ind_le {p q : Prop} (hp : p → q) : ind p ≤ ind q := by
  by_cases hh : p
  · simp [ind,hh,hp hh]
  · simp [ind,hh]; split <;> simp

theorem ind_mem (p : Prop) : ind p ∈ unit := by unfold ind; split <;> simp [unit]

theorem cut_int {f : Fn} (hf : MonotoneOn f unit) (x : ℝ) {a b : ℝ} (ha : a ∈ unit)
    (hb : b ∈ unit) (hab : a ≤ b) :
    IntervalIntegrable (fun u => ind (f u < x)) volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hh : Icc a b ⊆ unit := Icc_subset_Icc ha.1 hb.2
  exact fun _ hu _ hv huv => ind_le fun hx => (hf (hh hu) (hh hv) huv).trans_lt hx

theorem cut_split {f : Fn} (hf : MonotoneOn f unit) (x : ℝ) (hs : s ∈ unit) :
    (∫ u in (0:ℝ)..1, ind (f u < x)) =
      (∫ u in (0:ℝ)..s, ind (f u < x)) + ∫ u in s..1, ind (f u < x) :=
  (intervalIntegral.integral_add_adjacent_intervals
    (cut_int hf x ⟨le_rfl,zero_le_one⟩ hs hs.1)
    (cut_int hf x hs ⟨zero_le_one,le_rfl⟩ hs.2)).symm

theorem cut_hi {f : Fn} (hf : MonotoneOn f unit) (hs : s ∈ unit) (hx : f s < x) :
    (∫ u in (0:ℝ)..1, ind (f u < x)) = s + ∫ u in s..1, ind (f u < x) := by
  rw [cut_split hf x hs]
  congr 1
  have he : EqOn (fun u => ind (f u < x)) (fun _ => 1) (uIcc (0:ℝ) s) := by
    rw [uIcc_of_le hs.1]
    intro u hu
    simp [ind, (hf ⟨hu.1,hu.2.trans hs.2⟩ hs hu.2).trans_lt hx]
  rw [intervalIntegral.integral_congr he]
  simp

theorem cut_lo {f : Fn} (hf : MonotoneOn f unit) (hs : s ∈ unit) (hx : x ≤ f s) :
    (∫ u in (0:ℝ)..1, ind (f u < x)) ≤ s := by
  have he : EqOn (fun u => ind (f u < x)) (fun _ => 0) (uIcc s 1) := by
    rw [uIcc_of_le hs.2]
    intro u hu
    simp [ind,not_lt.mpr (hx.trans (hf hs ⟨hs.1.trans hu.1,hu.2⟩ hu.1))]
  rw [cut_split hf x hs,intervalIntegral.integral_congr he]
  have hh := intervalIntegral.integral_mono_on hs.1
    (cut_int hf x ⟨le_rfl,zero_le_one⟩ hs hs.1)
    (intervalIntegrable_const (c := (1:ℝ))) (fun u _ => (ind_mem _).2)
  simpa using hh

theorem r_mem (F : Reduction) (x : ℝ) : F.plan.r x ∈ unit := by
  rw [Schedule.r,intervalIntegral.integral_of_le zero_le_one]
  exact unit_mean (μ := uniform) fun _ => ind_mem _

theorem r_eligible (hs : s ∈ unit) (hp : Shape F) (hx : s < F.plan.r x) :
    F.plan.U s < x :=
  lt_of_not_ge fun hn => hx.not_ge (cut_lo hp.mono hs hn)

theorem r_value (hp : Shape F) (hx : 0 < F.plan.r x) :
    F.plan.U (F.plan.r x) ≤ x := by
  have hr := r_mem F x
  have hsub : Ioo (0:ℝ) (F.plan.r x) ⊆ unit := Ioo_subset_Icc_self.trans
    (Icc_subset_Icc le_rfl hr.2)
  apply ContinuousWithinAt.closure_le (s := Ioo (0:ℝ) (F.plan.r x))
    (hf := (hp.cont _ hr).mono hsub) (hg := continuousWithinAt_const)
  · rw [closure_Ioo hx.ne]
    exact ⟨hx.le,le_rfl⟩
  · exact fun _ ht => (r_eligible (hsub ht) hp ht.2).le

theorem r_bound (hs : s ∈ unit) (hp : Shape F) (hx : F.plan.U s < x) :
    s ≤ F.plan.r x := by
  rw [Schedule.r, cut_hi hp.mono hs hx]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.2 fun _ _ => (ind_mem _).1)

/-- The duration along a path with remaining time s, integrated in
the same time coordinate as r and h. -/
theorem duration_split (F : Reduction) (x z : ℝ) (hs : s ∈ unit) :
    duration F (z,1-s) x =
      ∫ u in s..1, ind ((if z < u then F.plan.U u else F.plan.v u) < x) := by
  rw [duration_eq (one_sub_mem hs),Schedule.b]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1-s)
    (fun u => ind ((if z < u then F.plan.U u else F.plan.v u) < x)) 1
  rw [sub_sub_cancel,sub_zero] at he
  rw [← he]
  simp only [Schedule.W,lt_sub_iff_add_lt,add_comm z]

theorem pending_time (F : Reduction) (x : ℝ) (hs : s ∈ unit) (hzs : z < s) :
    duration F (z,1-s) x = ∫ u in s..1, ind (F.plan.U u < x) := by
  rw [duration_split _ _ _ hs]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.2]
  intro u hu; simp [hzs.trans_le hu.1]

theorem duration_le (hr : Regular F) (hs : s ∈ unit) (z x : ℝ) :
    duration F (z,1-s) x ≤ 1-s := by
  have hu := one_sub_mem hs
  have hi : IntegrableOn (fun u => ind (W F (z,u) < x)) (Ioc 0 (1-s)) := by
    exact Integrable.of_bound (ind_meas (measurableSet_lt
      ((W_meas hr).comp (measurable_const.prodMk measurable_id)) measurable_const)).aestronglyMeasurable
      _ (Eventually.of_forall fun _ => ind_norm _)
  rw [duration_eq hu,Schedule.b,intervalIntegral.integral_of_le hu.1]
  have he : EqOn (fun u => ind (F.plan.W z u < x)) (fun u => ind (W F (z,u) < x))
      (Ioc 0 (1-s)) := fun u ht => by simp only [W_eq (show u ∈ unit from ⟨ht.1.le,ht.2.trans hu.2⟩)]
  rw [setIntegral_congr_fun measurableSet_Ioc he]
  have hh := setIntegral_mono_on hi (integrableOn_const (C := (1:ℝ)) (by simp)) measurableSet_Ioc
    (fun _ _ => (ind_mem _).2)
  simpa [setIntegral_const,Real.volume_real_Ioc, max_eq_left hu.1] using hh


theorem price_mono (hp : Shape F) (z : ℝ) :
    MonotoneOn (fun u => if z < u then F.plan.U u else F.plan.v u) unit := by
  intro u hu v hv huv
  dsimp only
  split_ifs with h1 h2 h2
  · exact hp.mono hu hv huv
  · exact False.elim (h2 (h1.trans_le huv))
  · exact (hp.order u hu).trans (hp.mono hu hv huv)
  · exact hp.spent hu hv huv

theorem duration_lower (hp : Shape F) (hs : s ∈ unit) (z y : ℝ) :
    F.plan.r y - s ≤ duration F (z,1-s) y ∧
    min (F.plan.h y) z - s ≤ duration F (z,1-s) y := by
  let f := fun u => if z < u then F.plan.U u else F.plan.v u
  have hh {l : ℝ} (hl : l ≤ 1) (he : ∀ u ∈ unit, u < l → f u < y) :
      l-s ≤ duration F (z,1-s) y := by
    rcases le_total l s with hls | hsl
    · exact (sub_nonpos.mpr hls).trans (duration_mem F _ y).1
    have hu : l ∈ unit := ⟨hs.1.trans hsl,hl⟩
    rw [duration_split _ _ _ hs, ← intervalIntegral.integral_add_adjacent_intervals
      (cut_int (price_mono hp z) y hs hu hsl) (cut_int (price_mono hp z) y hu ⟨zero_le_one,le_rfl⟩ hl)]
    apply le_add_of_le_of_nonneg _ (intervalIntegral.integral_nonneg hl (fun _ _ => (ind_mem _).1))
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo hsl
      (intervalIntegrable_const (c := (1:ℝ))) (cut_int (price_mono hp z) y hs hu hsl)
      (fun u h => by
        have hx := he u ⟨hs.1.trans h.1.le,h.2.le.trans hl⟩ h.2
        change 1 ≤ ind (f u < y)
        simp [ind,hx])
    simpa using hb
  constructor
  · apply hh (r_mem F y).2
    intro u hu hul
    have he := r_eligible hu hp hul
    unfold f
    split
    · exact he
    · exact (hp.order u hu).trans_lt he
  · have hm : F.plan.h y ∈ unit := by
      rw [Schedule.h,intervalIntegral.integral_of_le zero_le_one]
      exact unit_mean (μ := uniform) fun _ => ind_mem _
    apply hh ((min_le_left _ _).trans hm.2)
    intro u hu hlu
    rw [show f u = F.plan.v u from ite_eq_right (not_lt.mpr (lt_min_iff.mp hlu).2.le)]
    exact lt_of_not_ge fun hn => (lt_min_iff.mp hlu).1.not_ge (cut_lo hp.spent hu hn)

end Sharp.Fixed.Loss
