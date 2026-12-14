module

public import ProphetSecretary.Proofs.Prices.DensityIntegrability
public import ProphetSecretary.Proofs.Prices.AreaMass
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Monotone

/-! Passage between derivative bounds and bounds on every interval.
The finite distribution functions need only be monotone. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Density

variable {a b x y : ℝ} {F f : ℝ → ℝ}

/-- Integrate on the differentiability set and change variables. Its
image lies between the two endpoint values even if F has jumps. -/
theorem derivative_mass (hm : Monotone F) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hxy : x ≤ y) (hi : IntervalIntegrable f volume a b)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo a b), f u ≤ deriv F u) :
    (∫ u in x..y, f u) ≤ F y - F x := by
  let S := Ioc x y ∩ {u | DifferentiableAt ℝ F u}
  have hs : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_of_differentiableAt ℝ F)
  have he : Ioc x y =ᵐ[volume] S := by
    filter_upwards [hm.ae_differentiableAt] with u hu
    exact ⟨fun h => ⟨h,hu⟩,fun h => h.1⟩
  have hc : S ⊆ Ioo a b := fun u hu => ⟨hx.1.trans hu.1.1,hu.1.2.trans_lt hy.2⟩
  have him : F '' S ⊆ Icc (F x) (F y) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨hm hu.1.1.le,hm hu.1.2⟩
  have hf : ∀ u ∈ S, HasDerivWithinAt F (deriv F u) S u :=
    fun u hu => (show DifferentiableAt ℝ F u from hu.2).hasDerivAt.hasDerivWithinAt
  have hj : IntegrableOn (fun _ => (1:ℝ)) (F '' S) volume :=
    (continuous_const.integrableOn_Icc).mono_set him
  have hv := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    hs hf (hm.monotoneOn S) _).mp hj
  have ht := integral_image_eq_integral_deriv_smul_of_monotoneOn hs hf (hm.monotoneOn S)
    (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one,setIntegral_const] at ht hv
  rw [intervalIntegral.integral_of_le hxy,Measure.restrict_congr_set he]
  refine (integral_mono_ae (hi.left.mono_set (hc.trans Ioo_subset_Ioc_self)) hv
    (ae_mono (Measure.restrict_mono hc le_rfl) hd)).trans ?_
  rw [← ht]
  exact (measureReal_mono him (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)).trans_eq (by
    rw [volume_real_Icc,max_eq_left (sub_nonneg.mpr (hm hxy))])

theorem derivative_from_mass (hm : Monotone F) (hab : a < b)
    (hi : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → (∫ u in x..y, f u) ≤ F y - F x) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), f x ≤ deriv F x := by
  let p := fun x => F x - ∫ u in a..x, f u
  have hp : MonotoneOn p (Ioo a b) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hlt
    · exact le_rfl
    have hu := hi.mono_set (c:=a) (d:=x) (by
      rw [uIcc_of_le hx.1.le,uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hx.2.le)
    have hv := hi.mono_set (c:=x) (d:=y) (by
      rw [uIcc_of_le hlt.le,uIcc_of_le hab.le]; exact Icc_subset_Icc hx.1.le hy.2.le)
    unfold p
    rw [← intervalIntegral.integral_add_adjacent_intervals hu hv]
    linarith only [h x hx y hy hlt]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hm.ae_differentiableAt,
    ae_restrict_of_ae hi.ae_hasDerivAt_integral] with x hx hd he
  rw [uIcc_of_le hab.le] at he
  have hg : HasDerivAt p (deriv F x - f x) x :=
    hd.hasDerivAt.sub (he (Ioo_subset_Icc_self hx) a (left_mem_Icc.mpr hab.le))
  have hs := hp.derivWithin_nonneg (x:=x)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),hg.deriv] at hs
  exact sub_nonneg.mp hs

end Sharp.Prices.Density
