module

public import ProphetSecretary.Proofs.Prices.DensityValue
public import ProphetSecretary.Proofs.Prices.DensityDom
public import ProphetSecretary.Proofs.Prices.Density
public import ProphetSecretary.Proofs.Prices.CrossingsApprox
public import ProphetSecretary.Proofs.Prices.AreaMass
import all ProphetSecretary.Proofs.Prices.DensityLimitWeak
import all ProphetSecretary.Proofs.Prices.ApproxXi
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Ordinary
open Game PS
variable {E : Normal} {x : ℝ} {n : ℕ}

open Density

theorem sigma_top (h : E.valid) : (data E).σ (top E) ≤ 1 := by
  obtain ⟨n,hn,hv⟩ := ((eventually_ge_atTop 1).and (Density.eventually_top h)).exists
  have hw : (approx E n).v (approx E n).active 1 = (approx E n).V := by
    simp [Game.v,Game.subset]
  exact Crossings.approx_sigma h hn (right_mem_Icc.mpr zero_le_one) (hv.le.trans_eq hw.symm)

private theorem cdf_lower (h : E.valid) (hn : 1 ≤ n) (hx : x ≤ top E) :
    (data E).σ x * E.q ≤ xiCDF (approx E n) E.q x := by
  let G := approx E n
  let t := (data E).σ x
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨(data E).σ_nonneg x, ((data E).σ_monotone hx).trans (sigma_top h)⟩
  have hG := Approx.finite h hn (Approx.maximum_eq h _ hn)
  have := sample_prob hG.bound
  let A : Set (Sample × ℝ) := Prod.snd ⁻¹' Ioo 0 t
  have ha : MeasurableSet A := measurable_snd measurableSet_Ioo
  have hm : (G.sample.prod uniform).real A = t := by
    rw [show A = Prod.snd ⁻¹' Ioo 0 t from rfl,measurePreserving_snd.measureReal_preimage
      measurableSet_Ioo.nullMeasurableSet,uniform,measureReal_restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo 0 t ⊆ Ioc (0:ℝ) 1 from fun _ hz =>
        ⟨hz.1,hz.2.le.trans ht.2⟩),Real.volume_real_Ioo_of_le ht.1,sub_zero]
  have hi : Integrable (A.indicator (fun _ => E.q)) (G.sample.prod uniform) :=
    (integrable_const _).indicator ha
  have hi' := test_int h hG (ind_meas x) (ind_unit x)
  rw [xiCDF,xi_eq h hG (ind_meas x) (ind_unit x)]
  refine le_trans (b := ∫ z, A.indicator (fun _ => E.q) z ∂G.sample.prod uniform)
    (by rw [integral_indicator ha,setIntegral_const,hm,smul_eq_mul]) (integral_mono_ae hi hi' ?_)
  have ha' : ∀ᵐ z ∂G.sample.prod uniform, z.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ha'] with z hz
  have hz' := Ioc_subset_Icc_self hz
  have hf : probLeft G z.2 z.1 ∈ Icc E.q 1 := (Approx.pair_mem hG hz' z.1).2
  have hq := (Area.q_range h).1
  have hf' := hq.trans_le hf.1
  simp only [Density.test,Approx.test,Approx.pair,min_eq_right hz.2,max_eq_right hz.1.le]
  by_cases hh : z ∈ A
  · have hl : Prices.price G z.2 z.1 ≤ x := by
      by_contra! hlt
      exact (show z.2 < t from hh.2).not_ge (Crossings.approx_sigma h hn hz'
        (hlt.le.trans (v_mono hG.bound hz' (fun _ h => h.1))))
    rw [indicator_of_mem hh,ind,ite_eq_left_iff.mpr (fun hn => (hn hl).elim),mul_one]
    exact (le_div_iff₀ hf').mpr (mul_le_of_le_one_right hq.le hf.2)
  · rw [indicator_of_notMem hh]
    exact mul_nonneg (div_nonneg hq.le hf'.le) (ind_unit x _).1


theorem sigma_d (h : E.valid) (hb : E.d < top E) : (data E).σ E.d ≤ c := by
  obtain ⟨hm,_,hl⟩ := price_approximation_verified E h hb
  have he (y : ℝ) (hy : y < E.d) : (data E).σ y ≤ c := by
    refine (mul_le_mul_iff_left₀ (Area.q_range h).1).mp ?_
    have hs := hl (smooth y E.d) (smooth_cont y E.d)
      ⟨1,fun u => by rw [abs_of_nonneg (smooth_unit y E.d u).1]; exact (smooth_unit y E.d u).2⟩
    refine le_trans (ge_of_tendsto hs ?_) ((smooth_sandwich h (Approx.original h) hy).2.trans
      ((cdf_le h E.d).trans (Area.R_d h).le))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (cdf_lower h hn (hy.trans hb).le).trans (smooth_sandwich h
      (Approx.finite h hn (hm n hn)) hy).1
  have hc : Continuous (data E).σ := by unfold Data.σ pos; fun_prop
  exact le_of_tendsto (hc.continuousWithinAt (s:=Iio E.d))
    (eventually_mem_nhdsWithin.mono he)


end Sharp.Prices.Ordinary
