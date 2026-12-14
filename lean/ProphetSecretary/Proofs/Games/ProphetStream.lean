module

public import ProphetSecretary.Proofs.Games.ProphetStreamTail
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Prophet
open Game


/- A perturbation of intensity εσ multiplies the maximum's distribution
function at t by exp(-ε σ((t,∞))). The same identity with -ε applies to
removal, since adding the removed marks restores the original game. -/

variable {G : Game} {σ : Law} {B ε t : ℝ}

theorem bounded_remove (h : G.bounded B) (σ : Law) :
    {G with ν := G.ν-σ}.bounded B := by
  have he : G.ν-σ ≤ G.ν := Measure.sub_le
  refine ⟨h.1,h.2.1,h.2.2.1,ae_mono he h.2.2.2.1,
    (he _).trans_lt h.2.2.2.2.1, fun x hx => ?_⟩
  exact (add_le_add (he _) le_rfl).trans_lt (h.2.2.2.2.2 x hx)

theorem enlarged_remove (h : G.Enlarged) (σ : Law) :
    {G with ν := G.ν-σ}.Enlarged := by
  obtain ⟨⟨B,hB⟩,hb,h0⟩ := h
  exact ⟨⟨B,bounded_remove hB σ⟩,hb,
    le_zero_iff.mp (((show G.ν-σ ≤ G.ν from Measure.sub_le) _).trans_eq h0)⟩

theorem enlarged_add (h : G.Enlarged) (hσ : positiveMarks σ B) :
    (G.addStream σ).Enlarged := by
  obtain ⟨⟨A,hA⟩,hb,h0⟩ := h
  have hp : positiveMarks σ (max A B) :=
    ⟨hσ.1,hσ.2.mono fun _ hy => ⟨hy.1,hy.2.trans (le_max_right _ _)⟩⟩
  have hz : σ {0} = 0 := by
    have hh : ∀ᵐ y ∂σ, y ≠ 0 := hσ.2.mono fun _ hy => hy.1.ne'
    simpa [ae_iff] using hh
  exact ⟨⟨_,bounded_addStream (Prize.widen hA (le_max_left _ _)) hp⟩,hb,
    by simp [Game.addStream,h0,hz]⟩

theorem enlarged_add_smul (h : G.Enlarged) (σ : Law) (hu : ∃ B, positiveMarks σ B)
    (ε : ℝ) : (G.addStream (ENNReal.ofReal ε • σ)).Enlarged := by
  obtain ⟨B,hB⟩ := hu
  exact enlarged_add h (hB.smul ENNReal.ofReal_lt_top)

theorem below_add (h : G.bounded B) (hσ : positiveMarks σ B) (ht : 0 ≤ t) :
    below (G.addStream σ) t = below G t * exp (-σ.real (Ioi t)) := by
  have : IsFiniteMeasure σ := ⟨hσ.1⟩
  have he := Slots.maximum_Iic (bounded_addStream h hσ) ht
  have hh := Slots.maximum_Iic h ht
  rw [Measure.map_apply (G.addStream σ).measurable_M measurableSet_Iic] at he
  rw [Measure.map_apply G.measurable_M measurableSet_Iic] at hh
  change _ = Slots.labelCDF G t * Slots.streamCDF (G.ν+σ) t at he
  rw [Slots.streamCDF_add h σ ht,← mul_assoc,← hh,Slots.maxLaw_Iic σ ht] at he
  have ha := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at ha
  exact ha

private def profile (G : Game) (σ : Law) (B ε : ℝ) :=
  G.J+B - ∫ t in Icc (0:ℝ) B, below G t * exp (-ε*σ.real (Ioi t))

private theorem profile_add (h : G.bounded B) (hσ : positiveMarks σ B)
    (hε : 0 ≤ ε) : (G.addStream (ENNReal.ofReal ε • σ)).P = profile G σ B ε := by
  have hm := hσ.smul (ENNReal.ofReal_lt_top (r:=ε))
  rw [benchmark (bounded_addStream h hm),profile]
  refine congrArg (fun z => G.J+B-z) (setIntegral_congr_fun measurableSet_Icc ?_)
  intro t ht
  rw [below_add h hm ht.1]
  simp [measureReal_def,ENNReal.toReal_ofReal hε]

private theorem profile_remove (h : G.bounded B) (hσ : positiveMarks σ B)
    (hle : σ ≤ G.ν) (hε : ε ∈ Icc (0:ℝ) 1) :
    {G with ν := G.ν - ENNReal.ofReal ε • σ}.P = profile G σ B (-ε) := by
  let μ := ENNReal.ofReal ε • σ
  let R := {G with ν := G.ν - μ}
  have hm : positiveMarks μ B := hσ.smul ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := ⟨hm.1⟩
  have hl : μ ≤ G.ν := by
    refine le_trans ?_ hle
    intro A
    rw [show μ = _ from rfl,smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hε.2)
  have he : R.addStream μ = G := by
    simp [Game.addStream,R,Measure.sub_add_cancel_of_le hl]
  have hr : R.bounded B := bounded_remove h μ
  rw [benchmark hr,profile]
  refine congrArg (fun z => G.J+B-z) (setIntegral_congr_fun measurableSet_Icc ?_)
  intro t ht
  have ha := below_add hr hm ht.1
  rw [he] at ha
  have hue : μ.real (Ioi t) = ε * σ.real (Ioi t) := by
    simp [μ,measureReal_def,ENNReal.toReal_ofReal hε.1]
  dsimp only
  rw [ha,hue,mul_assoc,← exp_add,neg_neg,neg_add_cancel,exp_zero,mul_one]


private theorem profile_deriv (h : G.bounded B) (hσ : positiveMarks σ B) :
    HasDerivAt (profile G σ B) (∫ y, G.excess 0 y ∂σ) 0 := by
  have : IsFiniteMeasure σ := ⟨hσ.1⟩
  let a (t : ℝ) := σ.real (Ioi t)
  let M := σ.real univ
  let F (ε t : ℝ) := below G t * exp (-ε*a t)
  let D (ε t : ℝ) := F ε t * (-a t)
  have ha : Antitone a := fun _ _ ht => measureReal_mono (Ioi_subset_Ioi ht)
  have hM : 0 ≤ M := measureReal_nonneg
  have hf (ε : ℝ) : Measurable (F ε) :=
    (below_meas h).mul (measurable_const.mul ha.measurable).exp
  have hb (t : ℝ) (ε : ℝ) (hε : ε ∈ Ioo (-1:ℝ) 1) :
      ‖D ε t‖ ≤ exp M * M := by
    have hu : a t ≤ M := measureReal_mono (subset_univ _)
    have hl : 0 ≤ a t := measureReal_nonneg
    have hx : -ε*a t ≤ M :=
      (mul_le_of_le_one_left hl (by linarith only [hε.1])).trans hu
    unfold D F
    rw [norm_mul,norm_neg,Real.norm_of_nonneg hl,Real.norm_of_nonneg
      (mul_nonneg (below_mem h t).1 (exp_pos _).le)]
    exact mul_le_mul ((mul_le_of_le_one_left (exp_pos _).le (below_mem h t).2).trans
      (Real.exp_le_exp.mpr hx)) hu hl (exp_pos _).le
  have hd (t ε : ℝ) : HasDerivAt (fun u => F u t) (D ε t) ε := by
    have he := ((((hasDerivAt_id' ε).neg).mul_const (a t)).exp).const_mul (below G t)
    refine he.congr_deriv ?_
    simp only [D,F,Pi.neg_apply,neg_one_mul,mul_assoc]
  have hi : Integrable (F 0) (volume.restrict (Icc 0 B)) := by
    refine Integrable.of_bound (hf _).aestronglyMeasurable 1 ?_
    filter_upwards with t
    simpa [F,Real.norm_of_nonneg (below_mem h t).1] using (below_mem h t).2
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun ε => (hf ε).aestronglyMeasurable) hi
    ((hf 0).mul ha.measurable.neg).aestronglyMeasurable
    (Eventually.of_forall hb) (integrable_const _) (Eventually.of_forall fun t ε _ => hd t ε)).2
  refine (he.const_sub (G.J+B)).congr_deriv ?_
  simp only [D,F,neg_zero,zero_mul,exp_zero,mul_one,mul_neg,integral_neg,neg_neg]
  exact (excess_tail h hσ).symm

theorem stream (h : G.Enlarged) (σ : Law) (hu : ∃ B, positiveMarks σ B) :
    HasDerivWithinAt (fun ε => (G.addStream (ENNReal.ofReal ε • σ)).P)
      (∫ x, G.excess 0 x ∂σ) (Ici 0) 0 ∧
    (σ ≤ G.ν → HasDerivWithinAt
      (fun ε => ({G with ν := G.ν - ENNReal.ofReal ε • σ} : Game).P)
      (-(∫ x, G.excess 0 x ∂σ)) (Ici 0) 0) := by
  obtain ⟨A,hA⟩ := h.1
  obtain ⟨B,hB⟩ := hu
  have hg := Prize.widen hA (le_max_left A B)
  have hm : positiveMarks σ (max A B) :=
    ⟨hB.1,hB.2.mono fun _ hy => ⟨hy.1,hy.2.trans (le_max_right _ _)⟩⟩
  have hd := profile_deriv hg hm
  constructor
  · refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (profile_add hg hm le_rfl)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact profile_add hg hm hε
  · intro hle
    have he := hd.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
    rw [mul_neg_one] at he
    refine he.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (profile_remove hg hm hle ⟨le_rfl,zero_le_one⟩)
    filter_upwards [Icc_mem_nhdsGE zero_lt_one] with ε hε
    exact profile_remove hg hm hle hε

end Sharp.PS.Prophet
