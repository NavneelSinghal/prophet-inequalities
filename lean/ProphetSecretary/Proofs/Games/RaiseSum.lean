module

public import ProphetSecretary.Proofs.Games.RaiseData
public import ProphetSecretary.Proofs.Games.TrialRestorePay
import all ProphetSecretary.Proofs.Games.TrialRestoreLimit

/-! Integrability and summability in the two estimates of lift.tex:291.
Every erased offer is between zero and y, so both gains are bounded by y
times the mass of its source. The sum of those masses is finite by the
finite positive intensity assumption. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G F : Game} {i j : ℕ} {y B : ℝ} {μ : Law}

def unguarded (F : Game) (j : ℕ) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, ∫ w, pos (x-F.W j t w) ∂F.sample

private theorem unguarded_int (hf : F.bounded B) (hb : F.bonus = 0)
    (j : ℕ) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    Integrable (unguarded F j) μ := by
  have := sample_prob hf
  have hu := Trial.RestoreLimit.extra_int hf hb j hi
  refine hu.integral_prod_left.congr ?_
  filter_upwards [hu.prod_right_ae] with x hx
  rw [integral_prod _ hx,unguarded,intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Trial.RestoreLimit.extra,F.W_clamp j _ (Ioc_subset_Icc_self ht)]

private theorem unguarded_le (hf : F.bounded B) (hb : F.bonus = 0)
    (j : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 y) : ‖unguarded F j x‖ ≤ y := by
  have := sample_prob hf
  rw [unguarded,intervalIntegral.integral_of_le zero_le_one]
  change ‖∫ t, (∫ w, pos (x-F.W j t w) ∂F.sample) ∂uniform‖ ≤ y
  refine (norm_integral_le_of_norm_le_const (C := y) ?_).trans_eq (by simp)
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with t ht
  refine (norm_integral_le_of_norm_le_const (C := y) ?_).trans_eq (by simp)
  filter_upwards with w
  rw [Real.norm_of_nonneg (show 0 ≤ pos _ from le_max_right _ _)]
  exact max_le ((sub_le_self _ (W_nonneg hf hb j w (Ioc_subset_Icc_self ht))).trans hx.2.le)
    (hx.1.trans hx.2).le

lemma erased_mem (G : Game) (i j : ℕ) (y : ℝ) :
    ∀ᵐ x ∂G.erased i y j, x ∈ Ioo 0 y := by
  unfold erased
  split
  · simp
  · exact ae_restrict_mem measurableSet_Ioo

lemma erased_mass_sum (h : Setup G i y) :
    Summable (fun j : G.indices => (G.erased i y j).real univ) := by
  have hc := h.unit.2.2
  rw [finiteCount,intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi] at hc
  have hs := ENNReal.summable_toReal (ENNReal.add_lt_top.mp hc).2.ne
  let f (j : ℕ) := if j ∈ G.indices then (G.erased i y j).real univ else 0
  have hh : Summable f := by
    refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le ?_ ?_ hs)
    · intro k
      unfold f
      split <;> first | exact measureReal_nonneg | exact le_rfl
    intro k
    by_cases hk : k ∈ G.active
    · have hp := (h.bound.2.2.1 k hk).1.1
      simp only [f,show k+1 ∈ G.indices from .inr ⟨k,hk,rfl⟩,ite_true,hk,erased,marks,
        Measure.restrict_apply measurableSet_Ioi,inter_self]
      split
      · simp
      · rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
        exact measureReal_mono Ioo_subset_Ioi_self
    · simp [f,indices,hk]
  exact (hh.subtype (fun j => j ∈ G.indices)).congr fun j => by simp [f,j.property]

private theorem unguarded_sum (h : Setup G i y)
    (hr : (old G i y).restores (G.raised i y) (G.erased i y))
    (hf : F.bounded B) (hb : F.bonus = 0) :
    Summable (fun j : G.indices => ∫ x, unguarded F j x ∂G.erased i y j) := by
  refine Summable.of_norm_bounded ((erased_mass_sum h).mul_left y) fun j => ?_
  have := (Trial.RestoreLimit.sigma_int hr (j := j) j.property).1
  apply norm_integral_le_of_norm_le_const
  exact (erased_mem G i j y).mono fun _ hx => unguarded_le hf hb j hx

lemma gain_eq_unguarded (h : Setup G i y) (j : ℕ) :
    G.integratedGain i j = unguarded (G.without (i+1)) j := by
  let F := G.without (i+1)
  have hf : F.bounded G.V := bounded_without h.bound _
  have hb : F.bonus = 0 := h.unit.1.2.1
  funext x
  let f := fun t => ∫ w, pos (x-F.W j t w) ∂F.sample
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : G.jointGain i j x s = f (1-s) := by
    have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self 1 hs.1⟩
    unfold f
    rw [Restore.same_price_law h.bound hf hb j ht
      (g := fun u => pos (x-u)) (by unfold pos; fun_prop)]
    apply integral_congr_ae
    filter_upwards with w
    let S := (F.without j).pending w (1-s)
    have hS : S ⊆ F.active := fun _ hi => hi.1.1
    have hS' : S ⊆ G.active := fun _ hi => (hS hi).1
    have hv : F.v S s = G.v S s := by
      rw [v,v,Game.subset,Game.subset,inter_eq_right.mpr hS,inter_eq_right.mpr hS']
      rfl
    change pos (x-G.v S s) = pos (x-F.v S (1-(1-s)))
    rw [sub_sub_cancel,hv]
  calc
    _ = ∫ s in (0:ℝ)..1, f (1-s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact fun _ hs => he _ hs
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
      rfl

theorem Tadd_sum (h : Setup G i y) (hr : (old G i y).restores (G.raised i y) (G.erased i y)) :
    Summable (fun j : G.indices =>
      ∫ x, (∫ t in (0:ℝ)..1, ∫ w, pos (x - (G.raised i y).W j t w)
        ∂(G.raised i y).sample) ∂G.erased i y j) := by
  obtain ⟨_,hf⟩ := hr.2.1.1.1
  exact unguarded_sum h hr hf hr.2.1.1.2.1

theorem Tadd_int (_h : Setup G i y) (hr : (old G i y).restores (G.raised i y) (G.erased i y))
    {j : ℕ} (hj : j ∈ G.indices) :
    Integrable (fun x => ∫ t in (0:ℝ)..1, ∫ w, pos (x - (G.raised i y).W j t w)
      ∂(G.raised i y).sample) (G.erased i y j) := by
  obtain ⟨_,hf⟩ := hr.2.1.1.1
  obtain ⟨hm,hi⟩ := Trial.RestoreLimit.sigma_int hr (j := j) hj
  exact unguarded_int hf hr.2.1.1.2.1 j hi

theorem summable_gain (h : Setup G i y)
    (hr : (old G i y).restores (G.raised i y) (G.erased i y)) :
    Summable (fun j : G.indices => ∫ x, G.integratedGain i j x ∂G.erased i y j) := by
  simp_rw [gain_eq_unguarded h]
  exact unguarded_sum h hr (bounded_without h.bound (i+1)) h.unit.1.2.1

theorem gain_int (h : Setup G i y) (hr : (old G i y).restores (G.raised i y) (G.erased i y))
    (hj : j ∈ G.indices) : Integrable (G.integratedGain i j) (G.erased i y j) := by
  rw [gain_eq_unguarded h]
  obtain ⟨hm,hi⟩ := Trial.RestoreLimit.sigma_int hr (j := j) hj
  exact unguarded_int (bounded_without h.bound (i+1)) h.unit.1.2.1 j hi

end Sharp.PS.Raise
