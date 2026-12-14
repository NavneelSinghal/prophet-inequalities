module

public import ProphetSecretary.Proofs.Games.RaiseLowerClock
import Mathlib.Tactic.Ring

/-! Average over reverse trial time. The weight 1-s is the probability
that the extra clock has already rung. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G F : Game} {i : ℕ} {y B D : ℝ}

private theorem reverse_int (h : G.bounded B) (hf : F.bounded D) (hb : F.bonus = 0)
    (j : ℕ) (x : ℝ) : IntervalIntegrable
      (fun s => ∫ w, pos (x-F.W j (1-s) w) ∂G.sample) volume 0 1 := by
  have := sample_prob h
  let f (z : ℝ × Sample) := pos (x-F.W j (max 0 (min 1 (1-z.1))) z.2)
  have hm : Measurable f := (measurable_const.sub ((measurable_W hf hb j).comp
    (measurable_snd.prodMk (measurable_const.sub measurable_fst)))).max measurable_const
  have hi : Integrable f (uniform.prod G.sample) := by
    refine Integrable.of_bound hm.aestronglyMeasurable |x| (.of_forall fun z => ?_)
    have hw := W_nonneg hf hb j z.2 (t:=max 0 (min 1 (1-z.1)))
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    rw [Real.norm_of_nonneg (show 0 ≤ f z from le_max_right _ _)]
    exact max_le ((sub_le_self _ hw).trans (le_abs_self x)) (abs_nonneg x)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine hi.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [f,F.W_clamp j _ (t:=1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩]

theorem joint_time_int (h : Setup G i y) (j : ℕ) (x : ℝ) :
    IntervalIntegrable (G.jointGain i j x) volume 0 1 := by
  have he : G.jointGain i j x = fun t =>
      ∫ w, pos (x-(G.without (i+1)).W j (1-t) w) ∂G.sample := by
    funext t
    rw [jointGain]
    apply integral_congr_ae
    refine .of_forall fun w => congrArg (fun z => pos (x-z)) ?_
    rw [W,sub_sub_cancel]
    refine Trial.equivalent_V ?_ rfl rfl rfl (fun _ _ => rfl)
    ext k
    exact ⟨fun hk => ⟨hk.2.1.1,hk.2⟩,fun hk => ⟨hk.1.1,hk.2⟩⟩
  rw [he]
  exact reverse_int h.bound (bounded_without h.bound _) h.unit.1.2.1 j x

theorem weighted_time (h : Setup G i y) (j : ℕ) (x : ℝ) :
    (1-G.meanTime i j x)*G.integratedGain i j x =
      ∫ s in (0:ℝ)..1, (1-s)*G.jointGain i j x s := by
  let f := G.jointGain i j x
  have hi : IntervalIntegrable f volume 0 1 := joint_time_int h j x
  have hs : IntervalIntegrable (fun s => s*f s) volume 0 1 :=
    hi.continuousOn_mul continuousOn_id
  have he : (∫ s in (0:ℝ)..1, (1-s)*f s) =
      G.integratedGain i j x - ∫ s in (0:ℝ)..1, s*f s := by
    rw [integratedGain,← intervalIntegral.integral_sub hi hs]
    simp only [sub_mul,one_mul,f]
  rw [he]
  by_cases hz : G.integratedGain i j x = 0
  · have hn (s : ℝ) : 0 ≤ f s := integral_nonneg fun _ => le_max_right _ _
    have hl : (∫ s in (0:ℝ)..1, s*f s) = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg zero_le_one fun s hs =>
        mul_nonneg hs.1 (hn s))
      exact (intervalIntegral.integral_mono_on zero_le_one hs hi
        (fun s hs => mul_le_of_le_one_left (hn s) hs.2)).trans_eq hz
    rw [hz,hl,mul_zero,sub_zero]
  · rw [meanTime,sub_mul,one_mul,div_mul_cancel₀ _ hz]

theorem after_clock (h : Setup G i y) (hf : (G.raised i y).Enlarged) (j : ℕ) (x : ℝ) :
    (1-G.meanTime i j x)*G.integratedGain i j x ∈ Icc 0
      (∫ t in (0:ℝ)..1, ∫ w, pos (x-(G.raised i y).W j t w) ∂(G.raised i y).sample) := by
  rw [weighted_time h]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun s hs => mul_nonneg
    (sub_nonneg.mpr hs.2) (integral_nonneg fun _ => le_max_right _ _),?_⟩
  let F := G.raised i y
  let f (t : ℝ) := ∫ w, pos (x-F.W j t w) ∂F.sample
  have he := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  rw [sub_self,sub_zero] at he
  refine le_trans ?_ he.le
  obtain ⟨C,hb⟩ := hf.1
  exact intervalIntegral.integral_mono_on zero_le_one
    ((joint_time_int h j x).continuousOn_mul (continuousOn_const.sub continuousOn_id))
    (reverse_int hb hb hf.2.1 j x) (fun _ hs => clock_lower h hf j x hs)

end Sharp.PS.Raise
