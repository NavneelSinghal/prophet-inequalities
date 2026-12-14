module

public import ProphetSecretary.Proofs.Windows.StripMesh
public import ProphetSecretary.Proofs.Windows.StripStarBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Midpoint and trapezoid bounds on one cell. The quotient of a
nonnegative decreasing affine numerator by the increasing concave ζ
admits a supporting line at every point. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.Windows.StripDP.Prefix
open Single

variable {x y m l t d : ℝ} {a : Test} {F : Fn}

theorem int_line (x y b d m : ℝ) :
    (∫ t in x..y, b + d*(t-m)) = (y-x)*(b+d*((x+y)/2-m)) := by
  have hc : Continuous (fun t => d*(t-m)) :=
    continuous_const.mul (continuous_id'.sub continuous_const)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

theorem affine_line (h : x < y)
    (he : ∀ z ∈ Icc (0:ℝ) 1, F (line z x y) = line z (F x) (F y))
    (ht : t ∈ Icc x y) : F t = F x + (F y-F x)/(y-x)*(t-x) := by
  have hp := sub_pos.mpr h
  have hh : (t-x)/(y-x) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hp.le,(div_le_one hp).mpr (sub_le_sub_right ht.2 _)⟩
  have hg := div_mul_cancel₀ (t-x) hp.ne'
  have hu := he _ hh
  rw [show line ((t-x)/(y-x)) x y = t by unfold line; linarith only [hg]] at hu
  rw [hu]
  unfold line
  ring

private theorem estimates (h : x < y) (hi : IntervalIntegrable F volume x y)
    (hs : ∀ m ∈ Icc x y, ∃ d : ℝ, ∀ t ∈ Icc x y, F m + d*(t-m) ≤ F t) :
    (y-x)*F ((x+y)/2) ≤ (∫ t in x..y, F t) ∧
    (∫ t in x..y, F t) ≤ (y-x)*((F x+F y)/2) := by
  have hlin (b d m : ℝ) :
      IntervalIntegrable (fun t => b + d*(t-m)) volume x y :=
    (continuous_const.add
      (continuous_const.mul (continuous_id'.sub continuous_const))).intervalIntegrable _ _
  constructor
  · obtain ⟨d,hd⟩ := hs ((x+y)/2) ⟨by linarith, by linarith⟩
    have hu := intervalIntegral.integral_mono_on h.le (hlin _ d _) hi hd
    simpa only [int_line,sub_self,mul_zero,add_zero] using hu
  let D := (F y-F x)/(y-x)
  have he : F x+D*(y-x) = F y := by
    unfold D
    rw [div_mul_cancel₀ _ (sub_pos.mpr h).ne']
    ring
  have hu (t : ℝ) (ht : t ∈ Icc x y) : F t ≤ F x + D*(t-x) := by
    obtain ⟨d,hd⟩ := hs t ht
    rcases le_total D d with hd'|hd'
    · linarith only [hd y (right_mem_Icc.mpr h.le),he,
        mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ht.2)]
    linarith only [hd x (left_mem_Icc.mpr h.le),
      mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ht.1)]
  refine (intervalIntegral.integral_mono_on h.le hi (hlin _ D _) hu).trans_eq ?_
  rw [int_line]
  congr 1
  linarith only [he]

private theorem zeta_support (ha : Grid.Valid a) (hl : l ∈ unit)
    (hm : m ∈ Icc 0 l) (ht : t ∈ Icc 0 l) :
    ζ a.p.L 1 l t ≤ ζ a.p.L 1 l m + a.p.L m*(t-m) := by
  have hu : Icc (0:ℝ) l ⊆ unit := Icc_subset_Icc le_rfl hl.2
  have hi {x y : ℝ} (hx : x ∈ Icc 0 l) (hy : y ∈ Icc 0 l) :
      IntervalIntegrable a.p.L volume x y :=
    (ha.hp.1.1.mono ((uIcc_subset_Icc hx hy).trans hu)).intervalIntegrable
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi hm ht) (hi ht (right_mem_Icc.mpr hl.1))
  unfold ζ
  rcases le_total m t with h|h
  · have H := intervalIntegral.integral_mono_on h (hi hm ht) intervalIntegrable_const
      (fun z hz => ha.hp.2.2.1 (hu hm) (hu ⟨hm.1.trans hz.1,hz.2.trans ht.2⟩) hz.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    linarith only [H,he]
  have H := intervalIntegral.integral_mono_on h intervalIntegrable_const (hi ht hm)
    (fun z hz => ha.hp.2.2.1 (hu ⟨ht.1.trans hz.1,hz.2.trans hm.2⟩) (hu hm) hz.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_symm m t] at H
  linarith only [H,he]

theorem quotient_estimates (ha : Grid.Valid a) (hl : l ∈ unit)
    (hz : 0 < ζ a.p.L 1 l 0) (h : x < y) (hx : 0 ≤ x) (hy : y ≤ l)
    (hf : ContinuousOn F (Icc x y)) (hn : ∀ t ∈ Icc x y, 0 ≤ F t)
    (hd : d ≤ 0) (he : ∀ t ∈ Icc x y, F t = F x + d*(t-x)) :
    (y-x)*(F ((x+y)/2)/ζ a.p.L 1 l ((x+y)/2)) ≤ (∫ t in x..y, F t/ζ a.p.L 1 l t) ∧
    (∫ t in x..y, F t/ζ a.p.L 1 l t) ≤ (y-x)*((F x/ζ a.p.L 1 l x+F y/ζ a.p.L 1 l y)/2) := by
  let Z := ζ a.p.L 1 l
  have hs : Icc x y ⊆ Icc 0 l := Icc_subset_Icc hx hy
  have hg : MonotoneOn Z (Icc 0 l) :=
    zeta_mono ha.hp.1.1 (fun _ hu => (ha.L hu).le) zero_le_one hl
  have hp (t) (ht : t ∈ Icc x y) : 0 < Z t :=
    hz.trans_le (hg (left_mem_Icc.mpr hl.1) (hs ht) (hs ht).1)
  apply estimates h ((hf.div ((zeta_cont ha.hp.1.1 1 hl).mono hs)
    (fun _ hu => (hp _ hu).ne')).intervalIntegrable_of_Icc h.le)
  intro m hm
  let k := F m/Z m
  have hk : 0 ≤ k := div_nonneg (hn m hm) (hp m hm).le
  have hm' : k*Z m = F m := div_mul_cancel₀ _ (hp m hm).ne'
  let r := (d-k*a.p.L m)/Z m
  have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hd.trans (mul_nonneg hk (ha.L ⟨(hs hm).1, (hs hm).2.trans hl.2⟩).le)))
    (hp m hm).le
  have hr' : r*Z m = d-k*a.p.L m := div_mul_cancel₀ _ (hp m hm).ne'
  refine ⟨r, fun t ht => ?_⟩
  have hz' : Z t ≤ Z m + a.p.L m*(t-m) := zeta_support ha hl (hs hm) (hs ht)
  have hf' : F t = F m+d*(t-m) := by linarith only [he t ht,he m hm]
  have hn' : 0 ≤ (t-m)*(Z t-Z m) := by
    rcases le_total m t with h'|h'
    · exact mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (hg (hs hm) (hs ht) h'))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (sub_nonpos.mpr (hg (hs ht) (hs hm) h'))
  change k + r*(t-m) ≤ F t/Z t
  rw [le_div_iff₀ (hp t ht)]
  linarith only [mul_le_mul_of_nonneg_left hz' hk,hm',hf',congrArg (· * (t-m)) hr',
    mul_nonpos_of_nonpos_of_nonneg hr hn']

end Sharp.Windows.StripDP.Prefix
