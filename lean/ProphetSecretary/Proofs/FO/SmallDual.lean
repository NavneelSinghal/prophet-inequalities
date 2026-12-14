module

public import ProphetSecretary.Proofs.FO.Fast

/-! The auxiliary supremum W and its integral, free-order.tex:747–760. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small
open Arrival
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n} {c : ℝ}

def W (X : Family n) (a : Fin n → ℝ) (u : ℝ) := dual (T X a) (max 0 (min u 1))

lemma W_at {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : W X a u = dual (T X a) u := by
  rw [W,min_eq_left hu.2,max_eq_right hu.1]

lemma W_anti (hX : Regular X) (ha : Speeds a) : Antitone (W X a) := by
  intro u v huv
  have hc (z : ℝ) : max 0 (min z 1) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  exact Loss.dual_anti (F := T X a) (fun _ hx => Loss.T_le hX ha hx.le) (hc u) (hc v)
    (max_le_max le_rfl (min_le_min huv le_rfl))

lemma W_trial (hX : Regular X) (ha : Speeds a) {u r : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hr : 0 < r) : (T X a r-u)/r ≤ W X a u := by
  rw [W_at hu]
  exact le_ciSup (Loss.dual_bdd (F := T X a) (fun _ hx => Loss.T_le hX ha hx.le) hu.1) ⟨r,hr⟩

lemma W_mem (hX : Regular X) (ha : Speeds a) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    W X a u ∈ Icc 0 (1-u) := by
  constructor
  · by_contra! h
    let r := 2/(-W X a u)
    have hr : 0 < r := by exact div_pos (by norm_num) (neg_pos.mpr h)
    have he : W X a u * r = -2 := by unfold r; field_simp [h.ne]
    linarith [(div_le_iff₀ hr).mp (W_trial hX ha hu hr), (T_mem hX ha hr.le).1, hu.2]
  · rw [W_at hu]
    apply ciSup_le
    intro z
    have hz : 0 < z.val := z.property
    rw [div_le_iff₀ hz]
    rcases le_total z.val 1 with h | h
    · linarith [Loss.T_le hX ha hz.le, mul_nonneg hu.1 (sub_nonneg.mpr h)]
    · linarith [T_le_one hX ha hz.le, mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr h)]

def cap (X : Family n) (a : Fin n → ℝ) (c : ℝ) :=
  (Icc (0:ℝ) 1).indicator (fun u => W X a u / (1-c*u))

def B (X : Family n) (a : Fin n → ℝ) (c : ℝ) := ∫ u in (0:ℝ)..1, cap X a c u

lemma cap_at {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : cap X a c u = W X a u / (1-c*u) :=
  indicator_of_mem hu _

lemma cap_mem (hX : Regular X) (ha : Speeds a) (hc : c ∈ Ico (0:ℝ) 1) (u : ℝ) :
    cap X a c u ∈ Icc 0 1 := by
  by_cases hu : u ∈ Icc (0:ℝ) 1
  · rw [cap_at hu]
    have hp := sub_pos.mpr ((mul_le_of_le_one_right hc.1 hu.2).trans_lt hc.2)
    exact ⟨div_nonneg (W_mem hX ha hu).1 hp.le, (div_le_one hp).mpr
      ((W_mem hX ha hu).2.trans (sub_le_sub_left (mul_le_of_le_one_left hu.1 hc.2.le) _))⟩
  · simp [cap,hu]

lemma cap_meas (hX : Regular X) (ha : Speeds a) (c : ℝ) : Measurable (cap X a c) :=
  ((W_anti hX ha).measurable.div
    (measurable_const.sub (measurable_const.mul measurable_id))).indicator measurableSet_Icc

lemma cap_int (hX : Regular X) (ha : Speeds a) (hc : c ∈ Ico (0:ℝ) 1) :
    IntervalIntegrable (cap X a c) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrable_const 1).mono' (cap_meas hX ha c).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (cap_mem hX ha hc u).1]
  exact (cap_mem hX ha hc u).2

lemma cap_bound (hX : Regular X) (ha : Speeds a) (hc : c ∈ Ico (0:ℝ) 1)
    {s : ℝ} (hs : 0 ≤ s) : (∫ u in (0:ℝ)..s, cap X a c u) ≤ B X a c := by
  rcases le_total s 1 with h | h
  · exact intervalIntegral.integral_mono_interval le_rfl hs h
      (Eventually.of_forall fun u => (cap_mem hX ha hc u).1) (cap_int hX ha hc)
  · rw [B, intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le zero_le_one,
      cap, setIntegral_indicator measurableSet_Icc, setIntegral_indicator measurableSet_Icc]
    rw [show Ioc (0:ℝ) s ∩ Icc 0 1 = Ioc 0 1 ∩ Icc 0 1 by ext u; simp; grind]

end Sharp.FO.Small
