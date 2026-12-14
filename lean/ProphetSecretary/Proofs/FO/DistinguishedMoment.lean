module

public import ProphetSecretary.Proofs.FO.DistinguishedActivation

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Polygon Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ} (p : LocalScore)

lemma y_meas : Measurable (fun x : ℝ => p.y (max 0 x)) :=
  (show Antitone (fun x => p.y (max 0 x)) from fun _ _ h =>
    p.anti (le_max_left _ _) (le_max_left _ _) (max_le_max_left _ h)).measurable

lemma rho_meas : Measurable (fun x : ℝ => rho p (max 0 x)) :=
  (show Monotone (fun x => rho p (max 0 x)) from fun _ _ h =>
    rho_mono p (le_max_left _ _) (le_max_left _ _) (max_le_max_left _ h)).measurable

def wrapped (X : Family n) (a : Fin n → ℝ) (i : Fin n) (f : ℝ → ℝ → ℝ) (x r : ℝ) :=
  a i * f (max 0 x) (T X a r)

lemma wrapped_linear (hX : Regular X) (a : Fin n → ℝ) (i : Fin n) (β : ℝ) :
    Measurable (Function.uncurry (wrapped X a i (linear p β))) :=
  measurable_const.mul (((Choice.kernel_meas hX p.a a).comp measurable_snd).mul
    (measurable_const.add (measurable_const.mul
      (measurable_const.sub ((y_meas p).comp measurable_fst)))))

lemma wrapped_marginal (hX : Regular X) (a : Fin n → ℝ) (i : Fin n) :
    Measurable (Function.uncurry (wrapped X a i (marginal p))) := by
  have m : Measurable (fun z : ℝ × ℝ => p.cost*(1-p.a*T X a z.2)) :=
    measurable_const.mul (measurable_const.sub (measurable_const.mul
      ((Choice.T_cont hX a).measurable.comp measurable_snd)))
  exact measurable_const.mul (((Choice.kernel_meas hX p.a a).comp measurable_snd).mul
    (measurable_const.add ((measurable_const.mul
      ((measurable_const.sub ((y_meas p).comp measurable_fst)).sub m)).mul
      (Measurable.ite (measurableSet_lt m ((rho_meas p).comp measurable_fst))
        measurable_const measurable_const))))

lemma linear_bdd {β : ℝ} (hβ : β ∈ Icc 0 p.B) {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ unitI) :
    ‖linear p β x t‖ ≤ lip p := by
  have ky := p.hy hx
  have k := Choice.kernel_mem p.ha ht.2
  have m := mul_nonneg hβ.1 (sub_nonneg.mpr ky.2)
  rw [linear,norm_of_nonneg (mul_nonneg k.1 (add_nonneg zero_le_one m))]
  exact mul_le_mul k.2 (add_le_add_right ((mul_le_of_le_one_right hβ.1
    (sub_le_self _ ky.1)).trans hβ.2) _) (add_nonneg zero_le_one m) (k.1.trans k.2)

lemma marginal_bdd {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ unitI) :
    ‖marginal p x t‖ ≤ lip p := by
  rw [norm_of_nonneg (marginal_nonneg p hx ht)]
  have k := Choice.kernel_mem p.ha ht.2
  apply (marginal_upper p hx ht).trans
  unfold lip
  rw [mul_comm (kernelP _ 1)]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg p.hB p.hc.1.le) p.ha.1.le)).trans
    (mul_le_mul_of_nonneg_left k.2 (add_nonneg zero_le_one p.hB))

def part (X : Family n) (a : Fin n → ℝ) (i : Fin n) (f : ℝ → ℝ → ℝ) :=
  slice (dropLaw X a i) (wrapped X a i f)

lemma part_swap (hX : Regular X) (ha : Speeds a) (i : Fin n) (f : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry (wrapped X a i f)))
    (hb : ∀ {x t : ℝ}, 0 ≤ x → t ∈ unitI → ‖f x t‖ ≤ lip p) :
    IntegrableOn (part X a i f) (Ioi 0) ∧
    Integrable (fun r => r*(∫ x in (0:ℝ)..1/r, wrapped X a i f x r)) (dropLaw X a i) ∧
    (∫ x in Ioi (0:ℝ), part X a i f x) =
      ∫ r, r*(∫ x in (0:ℝ)..1/r, wrapped X a i f x r) ∂dropLaw X a i := by
  have := drop_prob hX ha i
  apply swap _ (drop_pos hX ha i)
  apply joint_int _ (drop_pos hX ha i) hm (C := a i * lip p)
  filter_upwards [drop_support hX ha i] with r hr
  intro x _
  rw [wrapped,norm_mul,norm_of_nonneg (ha.1 i).le]
  exact mul_le_mul_of_nonneg_left (hb (le_max_left _ _) (T_mem hX ha hr.1)) (ha.1 i).le

lemma part_linear (i : Fin n) (β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    part X a i (linear p β) x = (1+β*(1-p.y x))*hazard X p.a a i (1/x) := by
  rw [part,slice,hazard,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  simp only [wrapped,max_eq_right hx,linear]
  ring

lemma part_sum (hX : Regular X) (ha : Speeds a) {x : ℝ} (hx : 0 < x) :
    (∑ i, part X a i (marginal p) x) = p.f x (profile X a x) := by
  have := dTi_finite hX ha
  have := dT_finite hX ha
  have := dT_atomless hX ha
  have m : Measurable (marginal p x) := by
    have m : Measurable (fun t => p.cost*(1-p.a*t)) :=
      measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_id))
    exact (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))).mul
      (measurable_const.add ((measurable_const.mul (measurable_const.sub m)).mul
        (Measurable.ite (measurableSet_lt m measurable_const) measurable_const measurable_const)))
  have hi (i : Fin n) : IntegrableOn (fun u => marginal p x (T X a u))
      (Icc 0 (1/x)) (dTi X a i) := by
    apply (integrable_const (lip p)).mono' (m.comp (Choice.T_cont hX a).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact marginal_bdd p hx.le (T_mem hX ha hu.1)
  have hr : 0 ≤ 1/x := by positivity
  calc
    _ = ∫ u in Icc (0:ℝ) (1/x), marginal p x (T X a u) ∂dT X a := by
      rw [dT,Measure.restrict_sum _ measurableSet_Icc,Measure.sum_fintype,
        integral_finsetSum_measure (fun i _ => hi i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [dTi,weighted_setIntegral (w := fun u => a i*u) (measurable_const.mul measurable_id)
        (speed_nn hX ha i) _ _ measurableSet_Icc]
      apply integral_congr_ae
      refine Eventually.of_forall fun u => ?_
      dsimp only [wrapped]
      rw [max_eq_right hx.le]
      ring
    _ = ∫ u in Icc (0:ℝ) (1/x), marginal p x (cum (dT X a) u) ∂dT X a :=
      setIntegral_congr_fun measurableSet_Icc (fun u hu => congrArg _ (cum_T hX ha hu.1).symm)
    _ = _ := by
      rw [integral_cum _ hr m,cum_T hX ha hr,profile_at hx]
      rfl

lemma wrap_integral (i : Fin n) (f : ℝ → ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in (0:ℝ)..1/r, wrapped X a i f x r) = a i*(∫ x in (0:ℝ)..1/r, f x (T X a r)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by positivity : 0 ≤ 1/r)]
  intro x hx
  simp only [wrapped,max_eq_right hx.1]

/-- Equations (hboth) and (dualbig). Use Fubini with the original drop
law, integrating along the interval 0 < x ≤ 1/r before summing labels.
The factor r cancels its length, producing the fixed moment a αᵢ. -/
lemma part_bound (hX : Regular X) (ha : Speeds a) (i : Fin n)
    {β : ℝ} (hβ : β ∈ Icc 0 p.B) :
    (∫ x in Ioi (0:ℝ), part X a i (linear p β) x) ≤
      (∫ x in Ioi (0:ℝ), part X a i (marginal p) x) + a i*(β*p.cost*p.a) := by
  have := drop_prob hX ha i
  obtain ⟨-,il,el⟩ := part_swap p hX ha i _ (wrapped_linear p hX a i β) (linear_bdd p hβ)
  obtain ⟨-,im,em⟩ := part_swap p hX ha i _ (wrapped_marginal p hX a i) (marginal_bdd p)
  let c := a i*(β*p.cost*p.a)
  have e : (∫ _ : ℝ, c ∂dropLaw X a i) = c := by simp
  rw [el,em,← show (∫ _ : ℝ, c ∂dropLaw X a i) = a i*(β*p.cost*p.a) from e,← integral_add im (integrable_const _)]
  apply integral_mono_ae il (im.add (integrable_const _))
  filter_upwards [drop_pos hX ha i] with r hr
  simp only [Pi.add_apply,wrap_integral _ _ hr]
  have h := moment p (one_div_nonneg.mpr hr.le) (T_mem hX ha hr.le) hβ
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (ha.1 i).le) hr.le).trans
  apply le_of_eq
  field_simp

end Sharp.FO.Big
