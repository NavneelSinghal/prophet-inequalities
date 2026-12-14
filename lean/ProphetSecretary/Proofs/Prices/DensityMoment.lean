module

public import ProphetSecretary.Proofs.Prices.DensityMomentTail
public import ProphetSecretary.Proofs.Prices.CrossingsApprox
public import ProphetSecretary.Proofs.Prices.AreaBounds

/-! Summing the logarithmic tails in the finite approximation.
The maximum law is unchanged and its distribution function is q
below the first positive ordinary support level. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Density
open Game

variable {E : Normal} {n : ℕ}

private theorem logF (h : E.valid) (hn : 0 < n) [Fintype (approx E n).active]
    {x : ℝ} (hx : 0 ≤ x) :
    -log (E.F x) = ∑ i : (approx E n).active, logTail ((approx E n).law i) x := by
  let G := approx E n
  have hb : G.bounded E.G.V := Approx.approx_bound h hn
  have hz : G.ν = 0 := rfl
  have : IsFiniteMeasure G.ν := by rw [hz]; infer_instance
  have he : (G.sample.map G.M).real (Iic x) = E.F x := by
    rw [Approx.maximum_eq h n hn,Normal.O,measureReal_def,
      Measure.map_apply E.ordinary.measurable_M measurableSet_Iic]
    rfl
  rw [measureReal_def,Measure.map_apply G.measurable_M measurableSet_Iic] at he
  change prob G.sample (fun w => G.M w ≤ x) = E.F x at he
  rw [maximum_cdf hb hx,hz,tprod_fintype] at he
  have hp (i : G.active) (_ : i ∈ Finset.univ) : 1 - (G.law i).real (Ioi x) ≠ 0 := by
    have := (hb.2.2.1 i i.property).1.1
    have ht : (G.law i).real (Ioi 0) < 1 := (Crossings.approx_basic h hn).1.success_lt i i.property
    exact (sub_pos.mpr (tail_mem ht hx).2).ne'
  simp only [show (0 : Law).real (Ioi x) = 0 by simp,neg_zero,exp_zero,mul_one] at he
  rw [← he,Real.log_prod hp,← Finset.sum_neg_distrib]
  rfl

private theorem sum_eq (h : E.valid) (hn : 0 < n) (ha : 0 ≤ E.a) (hv : E.a ≤ E.G.V) :
    (∑' i : (approx E n).active, ∫ x in E.a..E.G.V, logTail ((approx E n).law i) x) =
      E.KO - E.rate * E.a := by
  have hs := (Crossings.approx_basic h hn).1
  let : Fintype (approx E n).active := hs.finite.fintype
  let f (i : (approx E n).active) := logTail ((approx E n).law i)
  let F (x : ℝ) := ∑ i, f i x
  have hi {a b : ℝ} (ha : 0 ≤ a) (hv : a ≤ b) (i : (approx E n).active) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (f i) volume a b := by
    have := ((Approx.approx_bound h hn).2.2.1 i i.property).1.1
    exact logTail_int (hs.success_lt i i.property) ha hv
  have he : E.KO = ∫ x in (0:ℝ)..E.G.V, F x := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (ha.trans hv)]
    exact fun _ hx => logF h hn hx.1
  have hl : (∫ x in (0:ℝ)..E.a, F x) = E.rate * E.a := by
    rw [intervalIntegral.integral_of_le ha,← restrict_Ioo_eq_restrict_Ioc]
    have heq : EqOn F (fun _ => E.rate) (Ioo 0 E.a) := by
      intro x hx
      have hh : E.F x = E.q := by
        refine measureReal_congr ?_
        filter_upwards [Area.ordinary_gap h] with z hz
        exact ⟨fun hle => hz.resolve_right (fun ha => hx.2.not_ge (ha.trans hle)),
          fun he => he.le.trans hx.1.le⟩
      change (∑ i, f i x) = -log E.q
      rw [← hh]
      exact (logF h hn hx.1.le).symm
    rw [setIntegral_congr_fun measurableSet_Ioo heq,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioo,sub_zero,max_eq_left ha,mul_comm]
  have hI {a b : ℝ} (ha : 0 ≤ a) (hv : a ≤ b) : IntervalIntegrable F volume a b := by
    rw [show F = ∑ i, f i by ext x; exact (Finset.sum_apply x _ _).symm]
    exact IntervalIntegrable.sum Finset.univ (hi ha hv)
  rw [he,← intervalIntegral.integral_add_adjacent_intervals
    (hI le_rfl ha) (hI ha hv),hl,add_sub_cancel_left,tsum_fintype]
  exact (intervalIntegral.integral_finsetSum (hi ha hv)).symm

theorem moments (h : E.valid) (hn : 0 < n) :
    let G := approx E n
    ∃ N : ℕ → ℝ, (∑' i : G.active, N i) = E.KO - E.rate * E.a ∧
      ∀ i ∈ G.active, let v := (∫ y, y ∂G.law i) - success G i * E.a
                      0 ≤ v ∧ v ≤ N i ∧ v^2 ≤ 2*(E.G.V-E.a)*(N i-v) := by
  have ha := ((Area.d_pos h).trans (Area.d_lt h)).le
  have hm := Area.Mo_bounds h
  have hv := le_of_mul_le_mul_left (hm.1.trans hm.2) (sub_pos.mpr (Area.q_range h).2)
  obtain ⟨hs,hl,_⟩ := Crossings.approx_basic h hn
  refine ⟨fun i => ∫ x in E.a..E.G.V, logTail ((approx E n).law i) x, sum_eq h hn ha hv,?_⟩
  intro i hi
  obtain ⟨ho,hV⟩ := (Approx.approx_bound h hn).2.2.1 i hi
  exact source_moment ho hV ha hv (hl i hi) (hs.success_lt i hi)

end Sharp.Prices.Density
