module

public import ProphetSecretary.Proofs.Fixed.DirectRowSplit
public import ProphetSecretary.Proofs.Fixed.CheckMomentK
public import ProphetSecretary.Proofs.Fixed.CheckMoment
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss
variable {l L a A r b k x y q G s : ℝ} {f g : Fn} {c : Cells}

namespace Band
open RaisedCheck
variable {d : Band} {m : Cell} {j : Bracket}


attribute [local instance] uniform_prob
open CheckMoment
variable {β h C : ℝ}

private theorem spentPart_eq {G : ℝ → ℝ → ℝ} (hβ : β ∈ unit)
    (hi : Integrable (spentPart β G) timeLaw) :
    (∫ w, spentPart β G w ∂timeLaw) = ∫ z in β..1, ∫ s in (0:ℝ)..z, G z s := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  rw [integral_prod _ hi,intervalIntegral.integral_of_le hβ.2]
  have hh : volume.restrict (Ioc β 1) = uniform.restrict (Ioi β) := by
    rw [uniform,Measure.restrict_restrict measurableSet_Ioi,inter_comm,
      Ioc_inter_Ioi,max_eq_right hβ.1]
  rw [hh,← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [uniform_mem] with z hz
  change (∫ t, (fun s => ind (max β s < z) * G z s) (1-t) ∂uniform) = _
  rw [flip_mean (fun s => ind (max β s < z) * G z s)]
  by_cases hu : β < z
  · rw [Set.indicator_of_mem (show z ∈ Ioi β from hu),clip_time hz]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ:=uniform) z)] with s hs
    have he : s ≠ z := hs
    simp [ind,max_lt_iff,hu,le_iff_lt_or_eq,he]
  simp [ind,max_lt_iff,hu,Set.indicator]

private theorem diff_pos {a b : ℝ} (hb : 0 ≤ b) : pos (pos a - b) = pos (a-b) := by
  rcases le_total a 0 with h|h
  · simp [pos,max_eq_right h,hb,
      max_eq_right (sub_nonpos.mpr (h.trans hb))]
  simp [pos,max_eq_left h]

theorem cost_eq (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1) (hβ : β ∈ unit)
    (hr : r ∈ unit) (hh : h ∈ Icc r 1) (hc : 0 ≤ C)
    (hU : (affine l a).U r ≤ x) (hv : (affine l a).v h ≤ x) :
    cost l a β r h C x = F l a (pos (r-C)) x + K l a r h C x β := by
  let f := fun s => pos (r-s-C) * pos (x-(affine l a).U s)
  let g := fun z s => pos (max r (min h z)-s-C)*pos (x-(affine l a).v s)
  have he := Linear.bellman hl hu ha
  have hf : ContinuousOn f unit :=
    (show Continuous (fun s => pos (r-s-C)) by unfold pos; fun_prop).continuousOn.mul
      ((continuousOn_const.sub he.cont).sup continuousOn_const)
  obtain ⟨hi,hg⟩ := separate (F:=fun u =>
    pos (earlier r h u.1.1 u.1.2 - C)*pos (x-u.2)) (g:=g) hl ha.1 β
    (by unfold earlier pos; fun_prop) hf (by
      intro z t ht
      simp only [earlier,f,diff_pos hc]
      have h' := (min_le_right h z).trans ht.le
      rcases le_total r (min h z) with h₁|h₁
      · rw [max_eq_right h₁,show pos (min h z-(1-t)-C) = 0 from
          max_eq_right (by linarith),show pos (r-(1-t)-C) = 0 from max_eq_right (by linarith)]
      rw [max_eq_left h₁]) (by intro z t; simp only [earlier,g,diff_pos hc])
  have hw : pos (r-C) ∈ unit := ⟨le_max_right _ _,
    max_le ((sub_le_self _ hc).trans hr.2) zero_le_one⟩
  rw [cost,hg,spentPart_eq hβ hi,F_eq hl ha.1 hw,K_eq hl ha.1 hr hh hc x hβ]
  congr 1
  · have hc' : ContinuousOn (fun s => s*f s) unit := continuousOn_id.mul hf
    have hi' {u v : ℝ} (hu : u ∈ unit) (hv : v ∈ unit) :
        IntervalIntegrable (fun s => s*f s) volume u v :=
      (hc'.mono (by
        apply uIcc_subset_Icc <;> assumption)).intervalIntegrable
    have hz : (∫ s in pos (r-C)..1, s*f s) = 0 := by
      refine (intervalIntegral.integral_congr (g:=fun _ => 0) ?_).trans (by simp)
      rw [uIcc_of_le hw.2]
      intro s hs
      have hh' : r-s-C ≤ 0 := by linarith only [(le_max_left (r-C) 0).trans hs.1]
      simp only [f,show pos (r-s-C) = 0 from max_eq_right hh',zero_mul,mul_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi' (left_mem_Icc.mpr zero_le_one) hw) (hi' hw (right_mem_Icc.mpr zero_le_one)),hz,add_zero]
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hw.1]
    filter_upwards with s hs
    have hw' : 0 < r-C := lt_of_not_ge fun hn =>
      hs.1.not_ge (hs.2.trans (max_le hn le_rfl))
    have ht := hs.2.trans (max_eq_left hw'.le).le
    have hs' : s ∈ unit := ⟨hs.1.le,hs.2.trans hw.2⟩
    have hy := (he.mono hs' hr (by linarith)).trans hU
    simp only [f,pos,max_eq_left hw'.le,max_eq_left (sub_nonneg.mpr hy),
      max_eq_left (show 0 ≤ r-s-C by linarith)]
    ring
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hβ.2]
    intro z hz
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (hβ.1.trans hz.1)]
    intro s hs
    dsimp only [g]
    by_cases h' : s ≤ h
    · have hhi := he.spent ⟨hs.1,hs.2.trans hz.2⟩ ⟨hr.1.trans hh.1,hh.2⟩ h'
      rw [show pos (x-(affine l a).v s) = _ from max_eq_left (sub_nonneg.mpr (hhi.trans hv))]
    have hs' := max_le hh.1 (min_le_left h z)
    rw [show pos (max r (min h z)-s-C) = 0 from max_eq_right (by linarith),zero_mul,zero_mul]

end Band
end Sharp.Fixed.DirectCheck
