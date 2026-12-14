module

public import ProphetSecretary.Proofs.Games.TrialCutoffClock
public import ProphetSecretary.Proofs.Games.TrialCutoffB
public import ProphetSecretary.Proofs.Games.FirstFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the available time for any finite allocation of the cutoff weights.
The first-positive rule in the actual game still sees the entire stream
and every pending label. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cutoff
open Game

variable {E : Normal} {δ s : ℝ} {S : Set ℕ}

private theorem first_lt (h : E.valid) (hS : S ⊆ E.ordinary.active)
    (hs : s ∈ Ioc (0:ℝ) 1) (hv : E.G.v S s < E.d) : E.B S s < E.d := by
  have hb := bounded_subset h.2.2.2.1 S (Ioc_subset_Icc_self hs)
  have hc : (E.G.subset S s).finiteCount :=
    (E.G.intensity_subset S (Ioc_subset_Icc_self hs) _).trans_lt h.2.2.1
  have hf := (value_le_V hb (legal_firstPositive hb hc)).trans_lt hv
  have ha : S ⊆ E.G.active := fun _ hi => (hS hi).1
  have hl := fun i hi => labels h i (hS hi)
  have he := First.formula (unit h) ha hs (d_pos h).le (marks h) hl
  have hp := (First.generating_bounds (unit h) ha hs hl ⟨zero_le_one,le_rfl⟩).1
  by_contra! hle
  exact (sub_neg.mpr hf).not_ge (he.symm ▸ mul_nonneg
    (inv_nonneg.mpr (zero_le_one.trans hp)) (sub_nonneg.mpr hle))

namespace Budget

variable (b : Budget E)

def fits (δ : ℝ) : Prop :=
  b.total ≤ δ ∧ b.r ≤ stream E δ ∧ ∀ i ∈ b.F, b.f i ≤ weight E δ i

theorem limit_for_sample (h : E.valid) (hd : E.d ≤ 1) (hδ : δ ∈ Icc 0 (min E.d (1/2)))
    (hb : b.fits δ) (w : Sample) (hs : s ∈ Ioc (0:ℝ) 1)
    (hw : E.G.W 1 (1-s) w < E.d) : s ≤ E.d - b.save w := by
  rw [le_sub_comm]
  by_cases hu : s < E.d-δ
  · have hl := b.load_bounds ⟨(d_pos h).le,hd⟩ w
    exact (b.save_bounds h hd w).2.trans (hl.2.trans (hb.1.trans (by linarith)))
  let S := E.ordinary.pending w (1-s)
  have hS : S ⊆ E.ordinary.active := fun _ hi => hi.1
  let F := b.F.filter fun i => 1-s < (w.1 i).1
  have hF : (F : Set ℕ) ⊆ S := by
    intro i hi
    obtain ⟨hi',ht⟩ := Finset.mem_filter.mp hi
    exact ⟨b.sub hi',ht⟩
  rw [W,sub_sub_cancel] at hw
  have ht := (lower_B h hδ hs (not_lt.mp hu) hS F hF).trans_lt (first_lt h hS hs hw)
  have he : b.load s w = s*b.r + ∑ i ∈ F, b.f i := by
    rw [show F = _ from rfl,Finset.sum_filter]
    rfl
  have hl : s + b.load s w ≤ s + s * stream E δ + ∑ i ∈ F, weight E δ i := by
    rw [he,← add_assoc]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.2.1 hs.1.le))
      (Finset.sum_le_sum fun i hi => hb.2.2 i (Finset.mem_filter.mp hi).1)
  exact b.save_le h hd w (le_sub_iff_add_le'.mpr (hl.trans ht.le))

theorem time_for_sample (h : E.valid) (hd : E.d ≤ 1) (hδ : δ ∈ Icc 0 (min E.d (1/2)))
    (hb : b.fits δ) (w : Sample) :
    (∫ s in (0:ℝ)..1, ind (E.G.W 1 (1-s) w < E.d)) ≤ E.d - b.save w := by
  let t := E.d - b.save w
  have he := b.save_bounds h hd w
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (he.2.trans ((b.load_bounds ⟨(d_pos h).le,hd⟩ w).2.trans b.le)),
      (sub_le_self _ he.1).trans hd⟩
  have hi : Integrable ((Iic t).indicator (fun _ => (1:ℝ))) uniform :=
    (integrable_const _).indicator measurableSet_Iic
  have hm : (∫ s, (Iic t).indicator (fun _ => (1:ℝ)) s ∂uniform) = t := by
    rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one,
      uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      min_eq_right ht.2,Real.volume_real_Ioc,sub_zero,max_eq_left ht.1]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine le_trans (integral_mono_of_nonneg ?_ hi ?_) hm.le
  · filter_upwards with s
    simp [ind]
    split <;> simp
  · have hu : ∀ᵐ s ∂uniform, s ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hu] with s hs
    by_cases hw : E.G.W 1 (1-s) w < E.d
    · simp [ind,hw,indicator_of_mem
        (show s ∈ Iic t from b.limit_for_sample h hd hδ hb w hs hw)]
    · simp [ind,hw,indicator]
      split <;> simp

theorem time_bound (h : E.valid) (hd : E.d ≤ 1) (hδ : δ ∈ Icc 0 (min E.d (1/2)))
    (hb : b.fits δ) :
    E.cutoffTime ≤ E.d*(1-b.total)+max E.d (1/2)*b.total^2 := by
  have := sample_prob h.2.2.2.1
  have hi : Integrable (fun w => E.d - b.save w) E.G.sample :=
    (integrable_const _).sub (b.save_int h)
  refine le_trans (integral_mono_of_nonneg ?_ hi (.of_forall (b.time_for_sample h hd hδ hb))) ?_
  · filter_upwards with w
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by unfold ind; split <;> simp)
  rw [integral_sub (integrable_const _) (b.save_int h),integral_const,probReal_univ,one_smul]
  linarith only [b.save_mean h hd]

end Budget
end Sharp.PS.Cutoff
