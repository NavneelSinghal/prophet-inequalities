module

public import ProphetSecretary.Proofs.Windows.SingleRatio

/-! The constant part of the tail. Integration by parts with H and the
cumulative weight carries out the exchange of integrals in win:single. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Single
open Percentile Variation

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {D L : Fn} {p : Weights} {g Y : ℝ}

lemma W_pos (hp : p.valid g) (hx : x ∈ unit) : 0 ≤ p.W x :=
  (hp.2.2.2.2.2.2.2.2.2.1 x hx).2.1.1

namespace Slice
variable (s : Slice ρ G M t u)
include s

lemma W_int (hp : p.valid g) : IntervalIntegrable (p.W ∘ u.Y) volume 0 t := by
  obtain ⟨B,_,hB⟩ := W_bound hp
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le s.ht.1]
  have hw : Measurable p.W := hp.2.2.2.2.1.2
  refine (integrable_const B).mono' (hw.comp_aemeasurable
    (s.state.cont.aestronglyMeasurable measurableSet_Icc).aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (Real.norm_eq_abs _).trans_le (hB _ (s.state.maps hx))

lemma area_ac : AbsolutelyContinuousOnInterval (prim (area ρ G t u)) 0 t :=
  (s.a_cont.intervalIntegrable_of_Icc s.ht.1).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)

lemma area_cont : ContinuousOn (prim (area ρ G t u)) (Icc 0 t) := by
  have hc := s.area_ac.continuousOn
  rw [uIcc_of_le s.ht.1] at hc
  exact hc

lemma w_area (hp : p.valid g) :
    IntervalIntegrable (fun x => p.W (u.Y x) * u.w x * prim (area ρ G t u) x) volume 0 t :=
  ((s.W_int hp).mul_continuousOn (by
    rw [uIcc_of_le s.ht.1]; exact s.state.w_cont s.data)).mul_continuousOn
      (by rw [uIcc_of_le s.ht.1]; exact s.area_cont)

lemma moment_eq (p : Weights) :
    (∫ x in (0:ℝ)..t, p.H (u.Y x) * area ρ G t u x) = moment p G (ρ t) (u.Y t) := by
  unfold moment
  rw [← s.subst_zero (fun y => p.H y / ζ G (ρ t) (u.Y t) y ^ 2)
    (right_mem_Icc.mpr s.ht.1)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [area,dens]
  ring

lemma parts (hp : p.valid g) :
    (∫ x in (0:ℝ)..t, p.W (u.Y x)*u.w x*prim (area ρ G t u) x) + moment p G (ρ t) (u.Y t)
      = p.H (u.Y t) * mass G (ρ t) (u.Y t) := by
  have h := (H_lip hp).choose_spec.comp_absolutelyContinuousOnInterval
    (g := u.Y) (by rw [uIcc_of_le s.ht.1]; exact s.state.maps) s.acY
  have he := h.integral_deriv_mul_eq_sub s.area_ac
  rw [s.a_total,show prim (area ρ G t u) 0 = 0 by simp [prim], mul_zero, sub_zero] at he
  rw [← s.moment_eq p, ← intervalIntegral.integral_add (g := fun x => p.H (u.Y x) * area ρ G t u x)
    (s.w_area hp)
    ((((H_cont hp).comp s.state.cont s.state.maps).mul s.a_cont).intervalIntegrable_of_Icc s.ht.1)]
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le s.ht.1,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [s.state.pull s.data (H_deriv hp),in_open t] with x hd hx
  rw [(hd.comp x (s.state.Y_deriv s.data hx)).deriv,
    (prim_deriv s.ht.1 s.a_cont hx).deriv]
  rfl

end Slice

namespace Joint
variable (j : Joint ρ G M t u D L)
include j

lemma cost_int (hp : p.valid g) :
    IntervalIntegrable (fun x => p.W (u.Y x) * D x) volume 0 t :=
  (j.W_int hp).mul_continuousOn (by rw [uIcc_of_le j.ht.1]; exact j.Dcont)

lemma constant (hp : p.valid g) :
    p.H (u.Y t) - ρ t*G (u.Y t)*(∫ x in (0:ℝ)..t, p.W (u.Y x)*D x) ≤
      K p G (ρ t) (u.Y t) := by
  let k := 1/den G (ρ t) (u.Y t)
  have he := intervalIntegral.integral_mono_on j.ht.1 ((j.w_area hp).const_mul k)
    (j.cost_int hp) (by
      intro x hx
      calc
        _ = p.W (u.Y x)*((k*prim (area ρ G t u) x)*u.w x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (j.D_compare hx) (W_pos hp (j.state.maps hx)))
  rw [intervalIntegral.integral_const_mul,eq_sub_iff_add_eq.mpr (j.parts hp)] at he
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left he
    (mul_nonneg j.hb (j.data.range _ j.hy).1.le)) _).trans_eq ?_
  change _ = (p.H (u.Y t) + ρ t * G (u.Y t) * moment p G (ρ t) (u.Y t)) / den G (ρ t) (u.Y t)
  have hd := j.positive.den_pos
  unfold k
  field_simp
  unfold den
  ring

end Joint

end Sharp.Windows.Single
