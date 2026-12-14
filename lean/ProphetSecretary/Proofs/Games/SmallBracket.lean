module

public import ProphetSecretary.Proofs.Games.SmallData
public import ProphetSecretary.Proofs.Games.TrialMeas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game


/- Bound acceptance from below during the final y/(K+d) units of time,
and from above by the probability of reaching a trial during the final
y/(K-d) units. Waiting for the running reward excludes all times with
more than y/J units remaining. -/

variable {F : Game} {B : ℝ}

private def take (F : Game) (j : ℕ) (y t : ℝ) :=
  prob F.sample (fun w => F.H j t w ∧ F.W j t w < y)

private theorem take_mean (h : F.bounded B) (hb : F.bonus = 0) (j : ℕ) (y : ℝ) :
    Integrable (take F j y) uniform ∧ F.R j y = ∫ t, take F j y t ∂uniform := by
  have := sample_prob h
  let A := {z : Sample × ℝ | F.H j z.2 z.1 ∧ F.W j (max 0 (min 1 z.2)) z.1 < y}
  have hm : MeasurableSet A := (measurableSet_setOfPred.mpr (measurable_H h hb j)).inter
    (measurableSet_lt (measurable_W h hb j) measurable_const)
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f (F.sample.prod uniform) := (integrable_const _).indicator hm
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have he : (fun t => ∫ w, f (w,t) ∂F.sample) =ᵐ[uniform] take F j y := by
    filter_upwards [ht] with t ht
    have hu := integral_indicator_one (μ:=F.sample) (hm.preimage (measurable_prodMk_right (y:=t)))
    simpa [take,prob,f,A,preimage,Set.indicator, F.W_clamp j _ (Ioc_subset_Icc_self ht)] using hu
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_prod_symm f hi,integral_prod f hi,Game.R]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ht] with t ht
  simp [f,A,Set.indicator,ind,F.W_clamp j w (Ioc_subset_Icc_self ht)]

private theorem window {d : ℝ} (hd : 0 ≤ d) (a : ℝ) :
    (∫ t, (Ioi (1-d)).indicator (fun _ => a) t ∂uniform) = min 1 d * a := by
  rw [integral_indicator_const a measurableSet_Ioi,uniform,
    measureReal_restrict_apply measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,
    Real.volume_real_Ioc_of_le (max_le zero_le_one (sub_le_self 1 hd)),smul_eq_mul]
  rcases le_total d 1 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),sub_sub_cancel,min_eq_right h]
  · rw [max_eq_left (sub_nonpos.mpr h),sub_zero,min_eq_left h]

theorem bracket (h : F.Enlarged) (hJ : 0 < F.J) (j : ℕ)
    {y K d a e : ℝ} (hy : 0 < y) (hyJ : y ≤ F.J) (hK : 0 < K) (hJK : F.J ≤ K)
    (hd : 0 < d) (hdK : d < K) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hs : ∀ s ∈ Ioc (0:ℝ) (y/F.J), |reach F j (1-s) - a| ≤ e)
    (hl : ∀ s ∈ Ioc (0:ℝ) (y/F.J), ∀ w,
      s*(K-d) ≤ F.v ((F.without j).pending w (1-s)) s)
    (hu : ∀ s ∈ Ioc (0:ℝ) (y/F.J),
      prob F.sample (fun w => s*(K+d) < F.W j (1-s) w) ≤ e) :
    (a-2*e)/(K+d) ≤ F.R j y / y ∧ F.R j y / y ≤ (a+e)/(K-d) := by
  obtain ⟨⟨B,hB⟩,hb,_⟩ := h
  have := sample_prob hB
  have hp := add_pos hK hd
  have hn := sub_pos.mpr hdK
  have hlen : y/(K+d) ≤ y/F.J := div_le_div_of_nonneg_left hy.le hJ
    (hJK.trans (le_add_of_nonneg_right hd.le))
  have hlen' := hlen.trans ((div_le_one hJ).mpr hyJ)
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨hi,hR⟩ := take_mean hB hb j y
  rw [hR,le_div_iff₀ hy,div_le_iff₀ hy]
  constructor
  · have hlo : (∫ t, (Ioi (1-y/(K+d))).indicator (fun _ => a-2*e) t ∂uniform) ≤
        ∫ t, take F j y t ∂uniform := by
      refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi) hi ?_
      filter_upwards [ht] with t ht
      by_cases hw : 1-y/(K+d) < t
      · rw [indicator_of_mem (show t ∈ Ioi (1-y/(K+d)) from hw)]
        have h₀ : 1-t < y/(K+d) := by linarith only [hw]
        have h₁ : 1-t ∈ Ioc (0:ℝ) (y/F.J) := ⟨sub_pos.mpr ht.2,h₀.le.trans hlen⟩
        have h₂ := (abs_le.mp (hs _ h₁)).1
        have h₃ := hu _ h₁
        rw [sub_sub_cancel] at h₂ h₃
        have hx := (lt_div_iff₀ hp).mp h₀
        have hh : reach F j t ≤ take F j y t +
            prob F.sample (fun w => (1-t)*(K+d) < F.W j t w) := by
          refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
          intro w hw
          by_cases h : F.W j t w < y
          · exact Or.inl ⟨hw,h⟩
          · exact Or.inr (hx.trans_le (le_of_not_gt h))
        linarith only [hh,h₂,h₃]
      · rw [indicator_of_notMem (show t ∉ Ioi (1-y/(K+d)) from hw)]
        exact measureReal_nonneg
    rw [window (div_nonneg hy.le hp.le),min_eq_right hlen'] at hlo
    exact le_trans (by ring_nf; exact le_rfl) hlo
  · have hup : (∫ t, take F j y t ∂uniform) ≤
        ∫ t, (Ioi (1-y/(K-d))).indicator (fun _ => a+e) t ∂uniform := by
      refine integral_mono_ae hi ((integrable_const _).indicator measurableSet_Ioi) ?_
      filter_upwards [ht] with t ht
      have hzero (hu : ∀ w, y ≤ F.W j t w) : take F j y t = 0 := by
        have he : {w | F.H j t w ∧ F.W j t w < y} = ∅ :=
          eq_empty_of_forall_notMem fun w h => (hu w).not_gt h.2
        simp [take,prob,he]
      by_cases h₁ : 1-t ≤ y/F.J
      · have h₂ : 1-t ∈ Ioc (0:ℝ) (y/F.J) := ⟨sub_pos.mpr ht.2,h₁⟩
        by_cases hw : 1-y/(K-d) < t
        · rw [indicator_of_mem (show t ∈ Ioi (1-y/(K-d)) from hw)]
          have hr := (abs_le.mp (hs _ h₂)).2
          rw [sub_sub_cancel] at hr
          exact (show take F j y t ≤ reach F j t from
            measureReal_mono (fun _ hw => hw.1)).trans (by linarith only [hr])
        · rw [indicator_of_notMem (show t ∉ Ioi (1-y/(K-d)) from hw)]
          refine (hzero (fun w => ?_)).le
          have hr := hl _ h₂ w
          rw [sub_sub_cancel] at hr
          rw [W]
          exact ((div_le_iff₀ hn).mp (by linarith only [hw] : y/(K-d) ≤ 1-t)).trans hr
      · refine le_trans (hzero (fun w => ?_)).le (indicator_nonneg (fun _ _ => add_nonneg ha he) _)
        have hw := wait_le_V (bounded_subset hB ((F.without j).pending w t)
          (s:=1-t) ⟨sub_nonneg.mpr ht.2.le,sub_le_self 1 ht.1.le⟩)
        change (1-t)*F.J + F.bonus ≤ F.W j t w at hw
        rw [hb,add_zero] at hw
        exact ((div_lt_iff₀ hJ).mp (lt_of_not_ge h₁)).le.trans hw
    rw [window (div_nonneg hy.le hn.le)] at hup
    refine hup.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg ha he)).trans_eq ?_)
    ring

end Sharp.PS.Small
