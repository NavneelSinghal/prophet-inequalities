module

public import ProphetSecretary.Proofs.Games.RaiseTrial
public import ProphetSecretary.Proofs.Games.TrialRestorePayPoint
import all ProphetSecretary.Proofs.Games.RaiseLowerTime
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Percentile
open Game
variable {G : Game} {E : Normal} {i j : ℕ} {B x y s t : ℝ}

/-! lift.tex:422–446. Eligibility depends on the other clocks.
Resampling the clock of label i leaves the joint price unchanged
whenever the resampled clock has already rung. -/

def eligibility (G : Game) (i j : ℕ) (x s : ℝ) :=
  prob G.sample fun w => G.v (((G.without (i+1)).without j).pending w (1-s)) s < x

theorem eligibility_eq (G : Game) (i j : ℕ) (x s : ℝ) :
    eligibility G i j x s = prob G.sample fun w => (G.without (i+1)).W j (1-s) w < x := by
  simp only [eligibility,Raise.joint_price_eq,sub_sub_cancel]

theorem joint_int (h : G.bounded B) (hb : G.bonus = 0) (i j : ℕ) (x : ℝ) :
    IntervalIntegrable (G.jointGain i j x) volume 0 1 := by
  have he : G.jointGain i j x = fun t =>
      ∫ w, pos (x-(G.without (i+1)).W j (1-t) w) ∂G.sample := by
    funext t
    simp only [jointGain,Raise.joint_price_eq,sub_sub_cancel]
  rw [he]
  exact Raise.reverse_int h (bounded_without h _) hb j x

theorem ind_integral (G : Game) {p : Sample → Prop} (hp : MeasurableSet {w | p w}) :
    (∫ w, ind (p w) ∂G.sample) = prob G.sample p := by
  change (∫ w, {w | p w}.indicator (fun _ => (1:ℝ)) w ∂G.sample) = _
  rw [integral_indicator_const _ hp,smul_eq_mul,mul_one]
  rfl

theorem meas_ind {α : Type} [MeasurableSpace α] {p : α → Prop}
    (h : MeasurableSet {z | p z}) : Measurable (fun z => ind (p z)) :=
  Measurable.ite h measurable_const measurable_const

theorem eligibility_aux (G : Game) [IsProbabilityMeasure G.sample]
    {f : ℝ × Sample → ℝ} (hf : Measurable f) (x : ℝ) :
    Integrable (fun t => prob G.sample (fun w => f (t,w) < x)) uniform := by
  let g (z : ℝ × Sample) := ind (f z < x)
  have hm : Measurable g := meas_ind (measurableSet_lt hf measurable_const)
  have hi : Integrable g (uniform.prod G.sample) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
    unfold g ind
    split <;> simp
  refine hi.integral_prod_left.congr (.of_forall fun t => ?_)
  exact ind_integral G (p:=fun w => f (t,w) < x)
    (measurableSet_lt (hf.comp (measurable_const.prodMk measurable_id)) measurable_const)

theorem eligibility_int (h : G.bounded B) (hb : G.bonus = 0) (i j : ℕ) (x : ℝ) :
    IntervalIntegrable (eligibility G i j x) volume 0 1 := by
  have := sample_prob h
  let D := G.without (i+1)
  have hd : D.bounded B := bounded_without h _
  have hu : Measurable (fun z : ℝ × Sample => 1-z.1) := by fun_prop
  have hm := (measurable_W hd hb j).comp (measurable_snd.prodMk hu)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (eligibility_aux G hm x).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hu : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1.le⟩
  simp only [Function.comp_apply,D.W_clamp j _ hu,eligibility_eq]
  rfl

theorem refreshed_price (G : Game) (i j : ℕ) {p : ℝ × ℝ} (hp : p.1 ≤ 1-s) (w : Sample) :
    G.W j (1-s) (refresh i p w) =
      G.v (((G.without (i+1)).without j).pending w (1-s)) s := by
  rw [W,sub_sub_cancel]
  congr 1
  ext k
  by_cases hk : k = i
  · simp [pending,without,refresh,hk,hp.not_gt]
  · simp [pending,without,refresh,hk]

theorem after_clock (h : G.bounded B) (hi : i ∈ G.active)
    (j : ℕ) (x : ℝ) (hs : s ∈ Icc 0 1) :
    (1-s)*eligibility G i j x s ≤ prob G.sample (fun w => G.W j (1-s) w < x) := by
  have := sample_prob h
  have := (h.2.2.1 i hi).1.1
  let A := Iic (1-s) ×ˢ (univ : Set ℝ)
  let D := {w | G.v (((G.without (i+1)).without j).pending w (1-s)) s < x}
  have ha : (G.clocks i).real A = 1-s := by
    unfold A
    rw [clocks,ite_eq_left hi,measureReal_prod_prod,probReal_univ,mul_one,uniform,
      measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      min_eq_right (sub_le_self 1 hs.1),Real.volume_real_Ioc_of_le (sub_nonneg.mpr hs.2),sub_zero]
  change (1-s)*G.sample.real D ≤ _
  conv_lhs => rw [← ha,← measureReal_prod_prod]
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    (le_trans (measure_mono ?_) ((refresh_map h i).measure_preimage_le _))
  rintro ⟨p,w⟩ ⟨hp,hw⟩
  change G.W j (1-s) (refresh i p w) < x
  rw [refreshed_price G i j hp.1]
  exact hw

end Sharp.PS.Percentile
