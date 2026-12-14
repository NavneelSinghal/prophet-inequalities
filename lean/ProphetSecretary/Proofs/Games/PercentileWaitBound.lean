module

public import ProphetSecretary.Trials
public import ProphetSecretary.Proofs.Games.MomentWait
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second waiting rule and the mean of the triangular weight in lift.tex,
lines 353–376. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game

variable {E : Normal} {i : ℕ} {x y : ℝ}

private def takeHigh (i : ℕ) (y : ℝ) : Policy :=
  fun _ _ e => source e = i+1 ∧ y ≤ amount e

private theorem high_candidates (hi : i ∈ E.G.active) (y : ℝ) (z : ℝ × Sample) :
    E.G.candidates (takeHigh i y) z =
      if y ≤ (z.2.1 i).2 then {((z.2.1 i).1,i+1,(z.2.1 i).2)} else ∅ := by
  ext e
  constructor
  · rintro ⟨⟨j,hj,rfl⟩|⟨p,hp,rfl⟩,he,hv⟩
    · have h : j = i := Nat.succ.inj he
      subst j
      rw [ite_eq_left (show y ≤ (z.2.1 i).2 from hv)]
      rfl
    · exact (Nat.zero_ne_add_one i he).elim
  · split_ifs with h
    · rintro rfl
      exact ⟨Or.inl ⟨i,hi,rfl⟩,rfl,h⟩
    · simp

private theorem high_legal (hi : i ∈ E.G.active) (y : ℝ) : E.G.Legal (takeHigh i y) := by
  apply legal_of_decisions
  · intro e he
    exact (measurable_snd (E.G.measurable_event he)).inter
      ((measurableSet_eq_fun (he.snd.fst.comp measurable_snd) measurable_const).inter
        (measurableSet_le measurable_const (he.snd.snd.comp measurable_snd)))
  · refine .of_forall fun z => ?_
    rw [high_candidates hi]
    split_ifs
    · exact fun _ => ⟨_,rfl,fun _ hb => (congrArg Prod.fst (mem_singleton_iff.mp hb)).symm.le⟩
    · simp

private theorem high_lower (h : E.valid) (hi : i ∈ E.G.active) (y : ℝ) :
    1 + (1 - (E.G.law i).real (Iio y)) * (y - 1/2) ≤ E.G.V := by
  obtain ⟨he,hj,_,hg,_⟩ := h
  have := sample_prob hg
  have : IsProbabilityMeasure (E.G.law i) := (hg.2.2.1 i hi).1.1
  let f := fun t : ℝ => y - 1 + t
  let g := (Ici y).indicator (fun _ => (1:ℝ))
  have hiu : Integrable id uniform := continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Integrable f uniform := (integrable_const _).add hiu
  have hgi : Integrable g (E.G.law i) := (integrable_const _).indicator measurableSet_Ici
  have hfm : (∫ t, f t ∂uniform) = y - 1/2 := by
    have hm : (∫ t, t ∂uniform) = 1/2 := by
      rw [uniform,← intervalIntegral.integral_of_le zero_le_one]
      norm_num [integral_id]
    unfold f
    rw [integral_add (integrable_const _) (show Integrable (fun t => t) uniform from hiu),
      integral_const,probReal_univ,one_smul,hm]
    ring
  have hgm : (∫ a, g a ∂E.G.law i) = 1 - (E.G.law i).real (Iio y) := by
    unfold g
    rw [integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,
      mul_one,← compl_Iio,probReal_compl_eq_one_sub measurableSet_Iio]
  let q := fun p : ℝ × ℝ => 1 + f p.1 * g p.2
  have hq : Integrable q (uniform.prod (E.G.law i)) :=
    (integrable_const _).add (hf.mul_prod hgi)
  have hqm : (∫ p, q p ∂uniform.prod (E.G.law i)) =
      1 + (1 - (E.G.law i).real (Iio y)) * (y - 1/2) := by
    unfold q
    rw [integral_add (integrable_const _) (hf.mul_prod hgi), integral_const,
      probReal_univ,one_smul,integral_prod_mul,hfm,hgm,mul_comm]
  have hp := (label_marginal hg i hi).comp (measurePreserving_snd (μ := uniform))
  have hm : Measurable q := measurable_const.add
    ((measurable_const.add measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ici).comp measurable_snd))
  rw [← hqm,← integral_pull hp hm]
  apply le_trans _ (value_le_V hg (high_legal hi y))
  refine integral_mono_ae (hp.integrable_comp_of_integrable hq)
    (integrable_score hg (high_legal hi y)) ?_
  have ht := (measurePreserving_fst.comp hp).quasiMeasurePreserving.ae
    (show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  change (z.2.1 i).1 ∈ Ioc (0:ℝ) 1 at hz
  change q (z.2.1 i) ≤ E.G.score (first (E.G.candidates (takeHigh i y) z))
  rw [high_candidates hi]
  split_ifs with hy
  · rw [Slots.first_eq_of_inj (injOn_singleton _ _) ⟨rfl,fun _ hb =>
        (congrArg Prod.fst (mem_singleton_iff.mp hb)).symm.le⟩]
    simp [q,f,g,hy,score,hj,he.1.2.1,amount,elapsed,min_eq_right hz.2]
    linarith
  · norm_num [q,g,hy,first,firstIn,expiry,score,hj,he.1.2.1,amount,elapsed]

private theorem cap_value (h : E.valid) (hc : 0 < c) (hu : c < 0.723) :
    E.G.V < 2.611 := by
  have hb := h.2.2.2.1
  have := sample_prob hb
  have hm := integral_mono_ae (integrable_M hb) (integrable_const _) (M_le hb)
  rw [integral_const,probReal_univ,one_smul] at hm
  have hv := h.1.2.2
  rw [h.2.2.2.2.1] at hv
  have hv' : E.G.V < 0.723 * (1 + E.G.V) :=
    hv.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add_right hm _) hc.le).trans_lt
      (mul_lt_mul_of_pos_right hu (by linarith only [hb.1])))
  linarith only [hv']

private theorem truncate_weight (hx : 0 < x) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0:ℝ)..1, f s * pos (x-s)) = ∫ s in (0:ℝ)..min x 1, f s * (x-s) := by
  have hc : Continuous (fun s => f s * pos (x-s)) := by unfold pos; fun_prop
  have h₁ : (∫ s in (0:ℝ)..min x 1, f s * pos (x-s)) =
      ∫ s in (0:ℝ)..min x 1, f s * (x-s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (le_min hx.le zero_le_one)]
    exact fun _ ht => congrArg (f _ * ·) (max_eq_left (sub_nonneg.mpr (le_min_iff.mp ht.2).1))
  have h₂ : (∫ s in min x 1..1, f s * pos (x-s)) = 0 := by
    rcases le_total x 1 with h|h
    · rw [min_eq_left h]
      suffices (∫ s in x..1, f s * pos (x-s)) = ∫ _ in x..1, (0:ℝ) by simp [this]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h]
      intro s hs
      change f s * max (x-s) 0 = 0
      rw [max_eq_right (sub_nonpos.mpr hs.1),mul_zero]
    · rw [min_eq_right h,intervalIntegral.integral_same]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (min x 1))
    (hc.intervalIntegrable (min x 1) 1), h₁,h₂,add_zero]

private theorem area (hx : 0 < x) :
    (∫ s in (0:ℝ)..1, pos (x-s)) = x * min x 1 - (min x 1)^2/2 := by
  have h := truncate_weight hx (continuous_const (y := (1:ℝ)))
  simp only [one_mul] at h
  rw [h, intervalIntegral.integral_sub (g := fun s => s)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem moment (hx : 0 < x) :
    (∫ s in (0:ℝ)..1, s * pos (x-s)) = x * (min x 1)^2/2 - (min x 1)^3/3 := by
  have h := truncate_weight hx (f := fun s => s) continuous_id
  rw [h]
  simp_rw [show ∀ s : ℝ, s * (x-s) = x*s - s^2 from by intro s; ring]
  rw [intervalIntegral.integral_sub (f := fun s => x*s) (g := fun s => s^2)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((continuous_id.pow 2).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      integral_id,integral_pow]
  norm_num
  ring

theorem area_pos (hx : 0 < x) : 0 < ∫ s in (0:ℝ)..1, pos (x-s) := by
  rw [area hx]
  rcases le_total x 1 with h|h
  · rw [min_eq_left h]
    nlinarith [sq_pos_of_pos hx]
  · rw [min_eq_right h]
    linarith

theorem wait_ratio (h : E.valid) (hi : i ∈ E.G.active) (hx : x ∈ Ioo 0 y)
    (hc : 0 < c) (hu : c < 0.723) :
    (∫ s in (0:ℝ)..1, s * pos (x-s)) / (∫ s in (0:ℝ)..1, pos (x-s)) ≤
      1/2 - (1-(E.G.law i).real (Iio y))/19.332 := by
  have hp := area_pos hx.1
  rw [moment hx.1,area hx.1,show (19.332:ℝ) = 19332/1000 by norm_num,div_div_eq_mul_div]
  rw [area hx.1] at hp
  rcases le_or_gt x 1 with hs|hs
  · rw [min_eq_left hs] at hp ⊢
    calc
      _ = x/3 := (div_eq_iff hp.ne').mpr (by ring)
      _ ≤ _ := by
        have hn : 0 ≤ (E.G.law i).real (Iio y) := measureReal_nonneg
        linarith only [hn,hs]
  · rw [min_eq_right hs.le] at hp ⊢
    have := (show IsProbabilityMeasure (E.G.law i) from (h.2.2.2.1.2.2.1 i hi).1.1)
    have hr : 0 ≤ 1 - (E.G.law i).real (Iio y) := by
      rw [← probReal_compl_eq_one_sub measurableSet_Iio]
      exact measureReal_nonneg
    have hxy := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le (1/2)) hr
    -- For x > 1, multiply through by x − 1/2. This clears the
    -- denominator of (3x − 2)/(6x − 3) in the paper.
    rw [div_le_iff₀ hp]
    linarith only [hxy, high_lower h hi y, cap_value h hc hu]

end Sharp.PS.Percentile
