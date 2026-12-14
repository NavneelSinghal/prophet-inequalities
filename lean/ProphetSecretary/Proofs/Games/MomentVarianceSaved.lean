module

public import ProphetSecretary.Proofs.Games.MomentVarianceData
public import ProphetSecretary.Proofs.Games.FloorMass
public import ProphetSecretary.Proofs.Games.FirstStream
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

variable {E : Normal} {G : Game} {h : ℝ} {μ : Law} {j : ℕ}

namespace Saved

/-- The selected mark, keeping only samples whose winning source is j. -/
def wins (G : Game) (j : ℕ) :=
  {w | G.picked w ≠ expiry ∧ source (G.picked w) = j}

theorem wins_meas (hl : G.Legal G.optimal) (j : ℕ) : MeasurableSet (wins G j) := by
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  exact (measurableSet_eq_fun hm measurable_const).compl.inter
    (measurableSet_eq_fun hm.snd.fst measurable_const)

theorem wins_law (he : G.Extremal) (hj : j ∈ G.indices) :
    (G.sample.restrict (wins G j)).map (fun w => amount (G.picked w)) =
      (G.marks j).withDensity (fun x => ENNReal.ofReal (G.R j x)) := by
  obtain ⟨B,hB⟩ := he.1.1
  have := sample_prob hB
  have hl := Cut.legal_opt hB he.1.2.1 he.2.1
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  have hy : Measurable (fun w => amount (G.picked w)) := hm.snd.snd
  ext A hA
  have ht : (fun w => amount (G.picked w)) ⁻¹' A ∩ wins G j =
      {w | G.picked w ≠ expiry ∧ source (G.picked w) = j ∧ amount (G.picked w) ∈ A} := by
    ext w
    simp [wins,and_left_comm,and_comm]
  rw [Measure.map_apply hy hA, Measure.restrict_apply (hy hA), ht,
    withDensity_apply _ hA,← lintegral_indicator hA]
  cases j with
  | zero =>
    have hs : G.sample {w | G.picked w ≠ expiry ∧ source (G.picked w) = 0 ∧
        amount (G.picked w) ∈ A} = Cal.total G (Cal.sel G A) := by
      rw [Cal.sel_prob hB he.1.2.1 he.2.1 hA,selected,prob,ofReal_measureReal]
    rw [hs,Cal.total_added hB (Cal.obs_sel hB he.1.2.1 he.2.1 hA)]
    exact lintegral_congr_ae (.of_forall (Cal.added_sel hB he.1.2.1 A))
  | succ i =>
    have hi : i ∈ G.active := by simpa [indices] using hj
    change G.sample (Cal.Label.chosen G i A) = _
    rw [Cal.Label.total hB hi (Cal.Label.chosen_meas hl i hA)]
    exact lintegral_congr_ae (Cal.Label.chosen_mass hB he.1.2.1 hi A)

theorem int_wins (he : G.Extremal) (hj : j ∈ G.indices) (h : ℝ) :
    (∫ w in wins G j, saved h (amount (G.picked w)) ∂G.sample) =
      ∫ x, G.R j x * saved h x ∂G.marks j := by
  have hl := Cut.legal_opt he.1.1.choose_spec he.1.2.1 he.2.1
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  have hy : Measurable (fun w => amount (G.picked w)) := hm.snd.snd
  have hf : Measurable (saved h) := by unfold saved pos; fun_prop
  rw [← integral_map hy.aemeasurable hf.aestronglyMeasurable, wins_law he hj,
    integral_withDensity_eq_integral_toReal_smul (Floor.R_meas he j).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Floor.R_nonneg _ _ _)]

private theorem saved_abs (hh : 0 ≤ h) {x : ℝ} (hx : 0 ≤ x) :
    ‖saved h x‖ ≤ h^2 := by
  have hl : pos (h-x)^2 ≤ h^2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self h hx) hh) _
  rw [Real.norm_eq_abs,saved,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact sub_le_self _ (sq_nonneg _)

/-- Pair the trial price with an independent fresh mark. -/
def award (G : Game) (j : ℕ) (h : ℝ) (z : Sample × ℝ) (x : ℝ) :=
  ind (G.H j z.2 z.1 ∧ G.W j (max 0 (min 1 z.2)) z.1 < x) * saved h x

theorem award_meas (he : G.Extremal) (j : ℕ) (h : ℝ) :
    Measurable (Function.uncurry (award G j h)) := by
  have hB := he.1.1.choose_spec
  have hb := he.1.2.1
  have hh := measurableSet_setOfPred.mpr ((measurable_H hB hb j).comp
    (measurable_fst (β := ℝ)))
  exact (Measurable.ite (hh.inter (measurableSet_lt
    ((measurable_W hB hb j).comp measurable_fst) measurable_snd)) measurable_const
    measurable_const).mul (by unfold saved pos; fun_prop)

theorem award_int (he : G.Extremal) (j : ℕ) (hh : 0 ≤ h) [IsFiniteMeasure μ]
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) :
    Integrable (Function.uncurry (award G j h)) ((G.sample.prod uniform).prod μ) := by
  have := sample_prob he.1.1.choose_spec
  refine Integrable.of_bound (award_meas he j h).aestronglyMeasurable (h^2) ?_
  filter_upwards [(measurePreserving_snd (μ := G.sample.prod uniform)).quasiMeasurePreserving.ae hn]
    with z hz
  simp only [Function.uncurry,award,ind]
  split
  · rw [one_mul]
    exact saved_abs hh hz
  · simp [sq_nonneg]


theorem award_R (he : G.Extremal) (j : ℕ) (h x : ℝ) :
    (∫ z, award G j h z x ∂G.sample.prod uniform) = G.R j x * saved h x := by
  have := sample_prob he.1.1.choose_spec
  have hm := (award_meas he j h).comp
    (measurable_id.prodMk (measurable_const (a := x)))
  have hi : Integrable (fun z => award G j h z x) (G.sample.prod uniform) := by
    refine Integrable.of_bound hm.aestronglyMeasurable ‖saved h x‖ ?_
    filter_upwards with z
    unfold award ind
    split <;> simp
  rw [integral_prod _ hi, Game.R, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [award,G.W_clamp j w (Ioc_subset_Icc_self ht)]

theorem part_R (he : G.Extremal) (j : ℕ) (hh : 0 ≤ h) [IsFiniteMeasure μ]
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) :
    part G j (taken μ h) = ∫ x, G.R j x * saved h x ∂μ := by
  have := sample_prob he.1.1.choose_spec
  have hi := award_int he j hh hn
  simp_rw [← award_R he j h]
  have hi' : Integrable (fun z => ∫ y, award G j h z y ∂μ) (G.sample.prod uniform) :=
    hi.integral_prod_left
  rw [← integral_integral_swap hi, integral_prod _ hi']
  unfold part Trial.pay
  apply integral_congr_ae
  filter_upwards with w
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change (if G.H j t w then taken μ h (G.W j t w) else 0) =
    ∫ x, award G j h (w,t) x ∂μ
  simp only [award,G.W_clamp j w (Ioc_subset_Icc_self ht)]
  by_cases hw : G.H j t w
  · rw [ite_eq_left hw, taken]
    apply integral_congr_ae
    filter_upwards with x
    simp [ind,hw,ite_mul]
  · simp [ind,hw]

theorem part_eq (hE : E.valid) (hh : 0 ≤ h) (j : E.G.indices) :
    part E.G j.val (taken (E.G.marks j.val) h) =
      ∫ w in wins E.G j.val, saved h (amount (E.G.picked w)) ∂E.G.sample := by
  have hb := hE.2.2.2.1
  rw [int_wins hE.1 j.property]
  rcases j with ⟨_|i,hj⟩
  · have hf : E.G.finiteUnit := ⟨hE.1.1,hE.2.1,hE.2.2.1⟩
    let : IsFiniteMeasure E.G.ν := ⟨(First.stream_pos hf).1⟩
    exact part_R (μ := E.G.ν) hE.1 0 hh (hb.2.2.2.1.mono fun _ hx => hx.1)
  · have ho := (hb.2.2.1 i (by simpa [indices] using hj)).1
    have := ho.1
    exact part_R (μ := E.G.law i) hE.1 (i+1) hh ho.2.1

end Saved

open Saved

/-- Summing the selected saving over disjoint sources recovers the
difference between the initial squared shortfall and the final one. -/
theorem saved_eq (hE : E.valid) (hh : 0 ≤ h) :
    HasSum (fun j : E.G.indices => part E.G j.val (taken (E.G.marks j.val) h))
      (h^2 - ∫ w, pos (h-amount (E.G.picked w))^2 ∂E.G.sample) := by
  let G := E.G
  have hb : G.bounded G.V := hE.2.2.2.1
  have := sample_prob hb
  have hl := Cut.legal_opt hb hE.1.1.2.1 hE.1.2.1
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  have hy : Measurable (fun w => amount (G.picked w)) := hm.snd.snd
  have hn : ∀ᵐ w ∂G.sample, 0 ≤ amount (G.picked w) := by
    have ha := amounts_ae hb (p := fun x => 0 ≤ x) le_rfl
      (fun i hi => (hb.2.2.1 i hi).1.2.1) (hb.2.2.2.1.mono fun _ hx => hx.1)
    filter_upwards [ha] with w hw
    rcases (show G.picked w ∈ G.events w ∨ G.picked w = expiry from
      G.play_mem_or_expiry G.optimal (0,w)) with h | h
    · exact hw _ h
    · rw [h]; exact le_rfl
  have hi : Integrable (fun w => pos (h-amount (G.picked w))^2) G.sample := by
    have hf : Measurable (fun x => pos (h-x)^2) := by unfold pos; fun_prop
    refine Integrable.of_bound (hf.comp hy).aestronglyMeasurable (h^2) ?_
    filter_upwards [hn] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hw) hh) _
  let f := fun w => saved h (amount (G.picked w))
  have hi' : Integrable f G.sample := (integrable_const _).sub hi
  let A := fun j : G.indices => wins G j.val
  have hmA (j : G.indices) : MeasurableSet (A j) := wins_meas hl _
  have hdA : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact disjoint_left.mpr fun _ h₁ h₂ => hij (Subtype.ext (h₁.2.symm.trans h₂.2))
  have he : (∫ w in ⋃ j, A j, f w ∂G.sample) = h^2 -
      ∫ w, pos (h-amount (G.picked w))^2 ∂G.sample := by
    rw [← integral_indicator (MeasurableSet.iUnion hmA)]
    have hiA : (⋃ j, A j).indicator f = f := by
      funext w
      by_cases hw : G.picked w = expiry
      · have hz : f w = 0 := by simp [f,saved,hw,expiry,amount,pos,max_eq_left hh]
        exact indicator_apply_eq_self.mpr fun _ => hz
      · have hp : G.picked w ∈ G.events w := (G.play_mem_or_expiry G.optimal (0,w)).resolve_right hw
        have hwA : w ∈ ⋃ j, A j := mem_iUnion.mpr ⟨⟨_,source_index hp⟩,hw,rfl⟩
        exact indicator_of_mem hwA _
    rw [hiA]
    unfold f saved
    rw [integral_sub (integrable_const _) hi]
    simp
  simp_rw [part_eq hE hh]
  rw [← he]
  exact hasSum_integral_iUnion hmA hdA hi'.integrableOn

end Sharp.PS.Moment
