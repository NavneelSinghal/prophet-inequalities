module

public import ProphetSecretary.Proofs.Prices.EarlyMean
public import ProphetSecretary.Proofs.Prices.AreaBounds
public import ProphetSecretary.Proofs.Games.TrialCutoffData
public import ProphetSecretary.Proofs.Games.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The intensity of ordinary offers is dominated on intervals by the
increment of log F. The difference consists of one nonnegative correction
for each labelled offer. This allows us to integrate the two affine
bounds in ran.tex 1094–1117 directly by their level sets. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS Area
variable {E : Normal} {x y : ℝ}

theorem intensity_range (h : E.valid) :
    ∀ᵐ y ∂E.ordinary.intensity, y ∈ Icc E.d E.G.V := by
  rw [intensity,ae_add_measure_iff,Measure.ae_sum_iff]
  constructor
  · filter_upwards [Cutoff.marks h,(bound h).2.2.2.1] with y hy hy'
    exact ⟨hy,hy'.2⟩
  intro i
  split
  next hi =>
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Cutoff.labels h i hi).2,
      ae_restrict_of_ae ((bound h).2.2.1 i hi.1).2] with y hy hy' hy''
    exact ⟨hy'.resolve_left (show 0 < y from hy).ne',hy''⟩
  next => simp

theorem intensity_finite (h : E.valid) : IsFiniteMeasure E.ordinary.intensity := by
  obtain ⟨r,hr,hr'⟩ := exists_between (d_pos h)
  have he : E.ordinary.intensity univ = E.ordinary.intensity (Ioi r) :=
    measure_congr ((intensity_range h).mono fun _ hy =>
      ⟨fun _ => hr'.trans_le hy.1,fun _ => trivial⟩)
  exact ⟨he.trans_lt ((obound h).2.2.2.2.2 _ hr)⟩

private def rem (p : ℝ) := -log (1-p)-p

private theorem rem_mono {p r : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) (hr : r < 1) :
    rem p ≤ rem r := by
  have hu := sub_pos.mpr hr
  have hv := sub_pos.mpr (hpr.trans_lt hr)
  have he := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at he
  have he' : (1-r)/(1-p) ≤ 1 + (p-r) := by
    rw [div_le_iff₀ hv]
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hpr)]
  unfold rem
  linarith

private def part (E : Normal) (x : ℝ) (i : E.ordinary.active) :=
  (E.G.law i).real (Ioi x)

private theorem law_at (h : E.valid) (i : E.ordinary.active) :
    IsProbabilityMeasure (E.G.law i) := ((bound h).2.2.1 _ i.property.1).1.1

private theorem part_le (h : E.valid) (hx : 0 ≤ x) (i : E.ordinary.active) :
    part E x i ≤ E.pᵢ i := by
  have := law_at h i
  exact measureReal_mono (Ioi_subset_Ioi hx)

private theorem part_sum (h : E.valid) (hx : 0 ≤ x) : Summable (part E x) :=
  Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    (part_le h hx) (First.p_sum (Cutoff.unit h) (fun _ hi => hi.1))

private theorem log_sum (h : E.valid) (hx : 0 ≤ x) :
    Summable fun i => log (1-part E x i) := by
  simpa only [sub_eq_add_neg,Pi.neg_apply] using
    Real.summable_log_one_add_of_summable (part_sum h hx).neg

private theorem tail_eq (h : E.valid) (hx : 0 ≤ x) :
    E.ordinary.intensity.real (Ioi x) = E.G.ν.real (Ioi x) + ∑' i, part E x i := by
  have := First.stream_pos (Cutoff.unit h)
  have : IsFiniteMeasure E.G.ν := ⟨this.1⟩
  have hn : ∀ i, 0 ≤ part E x i := fun _ => measureReal_nonneg
  have he : E.ordinary.intensity (Ioi x) = E.G.ν (Ioi x) + ENNReal.ofReal (∑' i, part E x i) := by
    rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi,
      ENNReal.ofReal_tsum_of_nonneg hn (part_sum h hx)]
    congr 1
    unfold part
    rw [tsum_subtype E.ordinary.active (fun i => ENNReal.ofReal ((E.G.law i).real (Ioi x)))]
    apply tsum_congr
    intro i
    by_cases hi : i ∈ E.ordinary.active
    · have := law_at h ⟨i,hi⟩
      rw [ite_eq_left hi,Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hx),indicator_of_mem hi,ofReal_measureReal]
      rfl
    · simp [hi]
  rw [measureReal_def,he,ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (tsum_nonneg hn)]
  rfl


private theorem gap_eq (h : E.valid) (hx : 0 ≤ x) :
    -log (E.F x) - E.ordinary.intensity.real (Ioi x) =
      ∑' i, rem (part E x i) := by
  have ht := log_sum h hx
  have hv : IsFiniteMeasure E.ordinary.ν := ⟨(First.stream_pos (Cutoff.unit h)).1⟩
  have hp (i : E.ordinary.active) : 0 < 1-part E x i :=
    sub_pos.mpr ((part_le h hx i).trans_lt (Cutoff.labels h _ i.property).1)
  have he : E.F x = (∏' i, (1-part E x i)) * exp (-E.G.ν.real (Ioi x)) :=
    maximum_cdf (obound h) hx
  simp only [rem,he,← Real.rexp_tsum_eq_tprod hp ht,← exp_add,log_exp,tail_eq h hx,
    ht.neg.tsum_sub (part_sum h hx),tsum_neg]
  ring

theorem intensity_le_log (h : E.valid) (hx : 0 ≤ x) (hxy : x ≤ y) :
    E.ordinary.intensity.real (Ioc x y) ≤ log (E.F y) - log (E.F x) := by
  have := intensity_finite h
  have hy := hx.trans hxy
  have hs {z : ℝ} (hz : 0 ≤ z) : Summable (fun i => rem (part E z i)) :=
    (log_sum h hz).neg.sub (part_sum h hz)
  have ha := (hs hy).tsum_le_tsum (g := fun i => rem (part E x i)) (fun i => by
    have := law_at h i
    exact rem_mono measureReal_nonneg (measureReal_mono (Ioi_subset_Ioi hxy))
      ((part_le h hx i).trans_lt (Cutoff.labels h _ i.property).1)) (hs hx)
  rw [← gap_eq h hx,← gap_eq h hy] at ha
  rw [← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi hxy) measurableSet_Ioi]
  linarith

theorem F_zero (E : Normal) : E.F 0 = E.q :=
  measureReal_congr (Eventually.of_forall fun w =>
    ⟨fun h => le_antisymm h (E.ordinary.M_nonneg w),fun h => h.le⟩)

theorem F_mono (h : E.valid) : Monotone E.F := by
  have := sample_prob (obound h)
  intro x y he
  exact measureReal_mono (fun _ hx => (show E.O _ ≤ x from hx).trans he)

theorem F_pos (h : E.valid) (hx : 0 ≤ x) : 0 < E.F x :=
  (q_range h).1.trans_le ((F_zero E).symm.le.trans (F_mono h hx))

theorem F_top (h : E.valid) : E.F E.G.V = 1 := by
  have := sample_prob (obound h)
  exact (measureReal_congr (s := {w | E.O w ≤ E.G.V}) (t := univ)
    ((O_le h).mono fun _ hw => ⟨fun _ => trivial,fun _ => hw⟩)).trans probReal_univ

theorem log_lb (h : E.valid) : (data E).lb = -log (E.F (top E)) := by
  rw [Data.lb,z_eq h,sub_sub_cancel]

theorem low_rate (h : E.valid) (hb : E.d < top E) :
    E.ordinary.intensity.real (Ioc 0 (top E)) ≤ (data E).l - (data E).lb := by
  rw [log_lb h]
  change _ ≤ -log E.q - _
  simpa only [F_zero,neg_neg,sub_eq_add_neg,add_comm]
    using intensity_le_log h le_rfl ((d_pos h).trans hb).le

theorem high_rate (h : E.valid) (hb : E.d < top E) :
    E.ordinary.intensity.real (Ioc (top E) E.G.V) ≤ (data E).lb := by
  rw [log_lb h]
  simpa [F_top h] using intensity_le_log h ((d_pos h).trans hb).le (top_le h)

end Sharp.Prices.Early
