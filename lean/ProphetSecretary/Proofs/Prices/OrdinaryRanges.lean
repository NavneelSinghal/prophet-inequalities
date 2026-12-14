module

public import ProphetSecretary.Proofs.Prices.OrdinarySigma
public import ProphetSecretary.Proofs.Prices.EarlyMean
public import ProphetSecretary.Proofs.Prices.Area
public import ProphetSecretary.Proofs.Games.MomentWait
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Ordinary
open Game PS
variable {E : Normal} {x : ℝ} {n : ℕ}

open Area

theorem constant_of_top_le (h : E.valid) (hb : top E ≤ E.d) : E.constant := by
  have := D_prob h
  have he : (id : ℝ → ℝ) =ᵐ[E.D] fun _ => E.d := by
    filter_upwards [Early.D_ge h,D_le_top h] with z hz hz'
    exact le_antisymm (hz'.trans hb) hz
  simpa [Normal.constant] using Measure.map_congr he

theorem theta (h : E.valid) (hb : E.d < top E) :
    (data E).θ ∈ Ioo (0:ℝ) 1 ∧ E.p ∈ Ioc 0 (1-(data E).θ) := by
  have := D_prob h
  have hi : Integrable (fun y => y) E.D := ((bound h).2.2.1 0 (active h)).1.2.2
  have hp : 0 < E.p := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hθ : 0 < (data E).θ := by
    apply div_pos _ (sub_pos.mpr hb)
    have hpos : 0 < ∫ y, y-E.d ∂E.D := by
      refine (integral_pos_iff_support_of_nonneg_ae ((Early.D_ge h).mono fun _ hz =>
        sub_nonneg.mpr hz) (hi.sub (integrable_const E.d))).mpr ?_
      have hs := (Measure.mem_support_iff_forall _).mp (Cal.support_iff.mp
        (top_support h)) _ (Ioi_mem_nhds hb)
      exact hs.trans_le (measure_mono fun _ hy => (sub_pos.mpr hy).ne')
    simpa [integral_sub hi (integrable_const E.d)] using hpos
  have hu : E.p ≤ 1 - (data E).θ := by
    have hu : ∫ y, ({E.d} : Set ℝ).indicator (fun _ => top E - E.d) y ∂E.D ≤
        ∫ y, top E - y ∂E.D := by
      refine integral_mono_ae ((integrable_const _).indicator (measurableSet_singleton _))
        ((integrable_const _).sub hi) ?_
      filter_upwards [D_le_top h] with z hz
      by_cases he : z ∈ ({E.d} : Set ℝ)
      · rw [indicator_of_mem he,show z = E.d from he]
      · rw [indicator_of_notMem he]
        exact sub_nonneg.mpr hz
    rw [integral_indicator (measurableSet_singleton _),setIntegral_const,
      smul_eq_mul,integral_sub (integrable_const _) hi, integral_const,probReal_univ,one_smul] at hu
    rw [le_sub_comm]
    apply (div_le_iff₀ (sub_pos.mpr hb)).mpr
    change E.p * _ ≤ _ at hu
    linarith only [hu]
  exact ⟨⟨hθ,by linarith only [hp,hu]⟩,hp,hu⟩


theorem ranges (h : E.valid) (hb : E.d < top E)
    (hl : E.rate ∈ Ioo 0.04 0.65) (hc : c ∈ Icc 0.72 high)
    (hq : 0.52205 < E.q) (hv : E.G.V ∈ Ioo 1.3606 1.93) :
    (data E).ranges := by
  obtain ⟨hr,_,_,_,⟨ζ,hζ,hgap⟩,hd,_⟩ := area_verified E h hb hq hv.2
  have ha := hgap _ hb (top_support h)
  obtain ⟨ht,hp⟩ := theta h hb
  refine ⟨Ioo_subset_Icc_self hl,hc,d_lt h,?_,hr,ht,hp,⟨hv.1,?_⟩,
    top_le h,?_,?_,sigma_d h hb,sigma_top h⟩
  · exact (lt_add_of_pos_right _ hζ).trans_le ha
  · rw [Data.w,q_eq h]
    change E.G.V ≤ c * (1+(1-E.q))/(2*(1-c))
    rw [le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr c_lt_one))]
    linarith only [Moment.wait_bound h c_pos.le]
  · rw [Early.db_eq h hb]
    exact Moment.distinguished_lower h
  · rw [q_eq h]
    exact hd

end Sharp.Prices.Ordinary
