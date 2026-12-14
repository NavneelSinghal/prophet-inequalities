module

public import ProphetSecretary.Proofs.Prices.AreaMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper and lower bounds for the mean of the ordinary maximum
and for the value of the full game. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {x : ℝ}

theorem O_int (h : E.valid) : Integrable E.O E.ordinary.sample := integrable_M (obound h)

theorem O_le (h : E.valid) : ∀ᵐ z ∂E.ordinary.sample, E.O z ≤ E.G.V := M_le (obound h)

theorem Mo_bounds (h : E.valid) : E.Mo ∈ Icc ((1-E.q)*E.a) ((1-E.q)*E.G.V) := by
  have := sample_prob (obound h)
  let g (x : ℝ) := {z | E.O z = 0}.indicator (fun _ => x)
  have hi (x : ℝ) : Integrable (g x) E.ordinary.sample :=
    (integrable_const x).indicator (zero_meas E)
  have he (x : ℝ) : (∫ z, (E.O + g x) z ∂E.ordinary.sample) = E.Mo + E.q*x := by
    simp only [Pi.add_apply,integral_add (O_int h) (hi x)]
    unfold g
    rw [integral_indicator (zero_meas E), setIntegral_const,smul_eq_mul]
    rfl
  have hlo : E.a ≤ E.Mo + E.q*E.a := by
    rw [← he]
    simpa using (integral_mono_ae (integrable_const E.a) ((O_int h).add (hi E.a))
      (show (fun _ => E.a) ≤ᵐ[E.ordinary.sample] E.O + g E.a from by
        filter_upwards [ordinary_gap h] with z hz
        by_cases hx : E.O z = 0
        · simp [hx,g]
        · simpa [hx,g] using (hz.resolve_left hx)))
  have hhi : E.Mo + E.q*E.G.V ≤ E.G.V := by
    rw [← he]
    simpa using (integral_mono_ae ((O_int h).add (hi E.G.V)) (integrable_const E.G.V)
      (show E.O + g E.G.V ≤ᵐ[E.ordinary.sample] (fun _ => E.G.V) from by
        filter_upwards [O_le h] with z hz
        by_cases hx : E.O z = 0
        · simp [hx,g]
        · simpa [hx,g] using hz))
  exact ⟨by linarith, by linarith⟩

theorem Mo_lt (h : E.valid) (hq : 0.52205 < E.q) (hv : E.G.V < 1.93) : E.Mo < 1 := by
  have h1 := mul_le_mul_of_nonneg_left hv.le (sub_nonneg.mpr (q_range h).2.le)
  linarith only [(Mo_bounds h).2,hq,h1]

theorem F_meas (E : Normal) (x : ℝ) : MeasurableSet {z | E.O z ≤ x} :=
  measurableSet_le E.ordinary.measurable_M measurable_const

theorem F_le (h : E.valid) (x : ℝ) : E.F x ≤ 1 := by
  have := sample_prob (obound h)
  exact (measureReal_mono (μ := E.ordinary.sample) (subset_univ _)).trans_eq probReal_univ

theorem z_eq (h : E.valid) : (data E).z = 1 - E.F (top E) := by
  rw [Data.z,Data.w,q_eq h]
  change 1 - E.q - (E.F (top E) - E.q) = _
  ring

theorem area_upper (h : E.valid) (hb : E.d < top E) :
    (data E).I ≤ (data E).m * (top E - E.a) := by
  have := sample_prob (obound h)
  have ha := a_le h hb (top_support h)
  have h1 := (integrable_const (μ := E.ordinary.sample) (top E - E.a)).indicator (F_meas E (top E))
  have h2 := (integrable_const (μ := E.ordinary.sample) E.a).indicator (zero_meas E)
  have he : E.G.excess 1 (top E) ≤ E.F (top E)*(top E-E.a) + E.q*E.a := by
    rw [excess h]
    have hi := integral_mono_ae (excess_int h (top E)) (h1.add h2) (by
      filter_upwards [ordinary_gap h] with z hz
      have ht := (d_pos h).trans hb
      by_cases he : E.O z = 0
      · simp [he,ht.le,pos]
      have hy := hz.resolve_left he
      simp only [Pi.add_apply,Set.indicator,mem_ofPred_eq,he,ite_false,add_zero,pos]
      split <;> apply max_le <;> linarith)
    simp only [Pi.add_def] at hi
    rw [integral_add h1 h2,integral_indicator (F_meas E _),integral_indicator (zero_meas E),
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hi
    exact hi
  rw [area_eq h]
  change c * _ ≤ c * (E.F (top E)-E.q) * _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) c_pos.le

theorem cap (h : E.valid) : E.Mo + E.G.excess 1 (top E) ≤
    E.G.V + E.F (top E)*(top E-E.G.V) := by
  have := sample_prob (obound h)
  have h1 := integrable_const (μ := E.ordinary.sample) E.G.V
  have h2 := (integrable_const (μ := E.ordinary.sample) (top E-E.G.V)).indicator (F_meas E (top E))
  have h3 := excess_int h (top E)
  have hi := integral_mono_ae ((O_int h).add h3) (h1.add h2) (by
    filter_upwards [O_le h] with z hz
    simp only [Pi.add_apply,Set.indicator,mem_ofPred_eq,pos]
    split <;> rw [add_max] <;> apply max_le <;> linarith)
  simp only [Pi.add_def] at hi
  rw [integral_add (O_int h) h3,integral_add h1 h2,integral_indicator (F_meas E _),
    setIntegral_const,smul_eq_mul,integral_const,probReal_univ,one_smul] at hi
  rw [excess h]
  exact hi

theorem Mo_upper (h : E.valid) :
    E.Mo ≤ (data E).z * E.G.V + (data E).r * top E - (data E).I / c := by
  rw [z_eq h,area_eq h,mul_div_cancel_left₀ _ c_pos.ne']
  change E.Mo ≤ (1-E.F (top E))*_ + (E.F (top E)-E.q)*_ - _
  linarith only [cap h]

theorem V_upper (h : E.valid) :
    E.G.V ≤ c*(1+(1-(data E).z)*top E)/(1-c*(data E).z) := by
  have := sample_prob (obound h)
  have := D_prob h
  have ho : Offer E.D := ((bound h).2.2.1 0 (active h)).1
  have he := Prophet.change_P (bound h) (active h) ho ((bound h).2.2.1 0 (active h)).2
  rw [show E.G.change 0 E.D = E.G by simp [change,Normal.D],h.2.1] at he
  have hr : (∫ z, E.G.rivals 1 z ∂E.G.sample) = E.Mo := by
    simp_rw [rivals]
    exact integral_pull (project h) E.ordinary.measurable_M
  rw [hr] at he
  have hi := Prophet.excess_integrable (bound h) 0 ho
  have hu : (∫ x, E.G.excess 1 x ∂E.D) ≤ E.G.excess 1 (top E) := by
    simpa using (integral_mono_ae hi (integrable_const (E.G.excess 1 (top E))) (by
      filter_upwards [D_le_top h] with x hx
      rw [excess h,excess h]
      exact integral_mono (excess_int h x) (excess_int h _) fun _ =>
        max_le_max (sub_le_sub hx le_rfl) le_rfl))
  have hn : 0 ≤ E.F (top E) := measureReal_nonneg
  rw [z_eq h]
  apply (le_div_iff₀ (by nlinarith only [c_pos,c_lt_one,hn])).mpr
  have hk : E.G.V ≤ c*(1 + (E.G.V + E.F (top E)*(top E-E.G.V))) := by
    exact le_trans (h.1.2.2.trans (congrArg (c * ·) he)).le
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((add_le_add le_rfl hu).trans (cap h))) c_pos.le)
  linarith only [hk]

end Sharp.Prices.Area
