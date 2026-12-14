module

public import ProphetSecretary.Proofs.Windows.GridCells

/-! Bounded measurable integrands and the prefix integrals of the score tail. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Grid
open Variation

variable {a : Test} {D : Bool} {ρ Y w z : Fn} {q t x y b c : ℝ} {i j k : ℕ}

def ext (w : Fn) := w ∘ stop 1

lemma stop_unit (x) : stop 1 x ∈ unit := stop_mem zero_le_one x

lemma ext_eq (hx : x ∈ unit) (w : Fn) : ext w x = w x := congrArg w (stop_eq hx)

lemma ext_cont (h : ContinuousOn w unit) : Continuous (ext w) :=
  h.comp_continuous (stop_cont _) stop_unit

lemma moving {α : Type} [MeasurableSpace α] {l r : α → ℝ} {F : α → ℝ → ℝ}
    (hl : Measurable l) (hr : Measurable r) (hf : Measurable (Function.uncurry F)) :
    Measurable fun t => ∫ y in l t..r t, F t y := by
  have H (v w : α → ℝ) (hv : Measurable v) (hw : Measurable w) :
      Measurable fun t => ∫ y in Ioc (v t) (w t), F t y := by
    let A (t : α) := Ioc (v t) (w t)
    have hm : StronglyMeasurable (Function.uncurry fun t => (A t).indicator (F t)) := by
      have ha := (measurableSet_lt (hv.comp measurable_fst) (measurable_snd (β := ℝ))).inter
        (measurableSet_le measurable_snd (hw.comp measurable_fst))
      exact hf.stronglyMeasurable.indicator ha
    simpa only [A, integral_indicator measurableSet_Ioc] using
      (hm.integral_prod_right (ν := volume)).measurable
  exact (H l r hl hr).sub (H r l hr hl)

structure Reg (w : Fn) : Prop where
  meas : AEMeasurable w uniform
  bd : ∃ K, ∀ x ∈ unit, |w x| ≤ K

namespace Reg
lemma of_global (h : Measurable z) (he : EqOn z w unit)
    (hb : ∃ K, ∀ x ∈ unit, |w x| ≤ K) : Reg w := by
  refine ⟨h.aemeasurable.congr ?_,hb⟩
  rw [uniform]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact he (Ioc_subset_Icc_self hx)

lemma of_cont (h : ContinuousOn w unit) : Reg w := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact of_global (ext_cont h).measurable (fun _ hx => ext_eq hx _)
    ⟨K,fun x hx => (Real.norm_eq_abs _).symm.trans_le (hK x hx)⟩

lemma of_comp (h : ContinuousOn w unit) (hz : Measurable z) (hm : MapsTo z unit unit) :
    Reg (fun x => w (z x)) := by
  obtain ⟨B,hB⟩ := (of_cont h).bd
  exact of_global ((ext_cont h).measurable.comp hz) (fun _ hx => ext_eq (hm hx) _)
    ⟨B,fun _ hx => hB _ (hm hx)⟩

lemma mul (h : Reg w) (k : Reg z) : Reg (fun x => w x * z x) := by
  obtain ⟨A,hA⟩ := h.bd
  obtain ⟨B,hB⟩ := k.bd
  exact ⟨h.meas.mul k.meas,A*B,fun x hx => (abs_mul _ _).trans_le
    (mul_le_mul (hA x hx) (hB x hx) (abs_nonneg _) ((abs_nonneg _).trans (hA x hx)))⟩

lemma sub (h : Reg w) (k : Reg z) : Reg (fun x => w x - z x) := by
  obtain ⟨A,hA⟩ := h.bd
  obtain ⟨B,hB⟩ := k.bd
  exact ⟨h.meas.sub k.meas,A+B,fun x hx => (abs_sub _ _).trans (add_le_add (hA x hx) (hB x hx))⟩

lemma int (h : Reg w) : IntervalIntegrable w volume 0 1 := by
  obtain ⟨K,hK⟩ := h.bd
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one, IntegrableOn,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine (integrable_const K).mono' h.meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (Real.norm_eq_abs _).trans_le (hK _ (Ioc_subset_Icc_self hx))

lemma primitive (h : IntervalIntegrable w volume 0 1) : Reg (prim w) := by
  have hc := intervalIntegral.continuousOn_primitive_interval (integrable_uIcc h zero_le_one)
  rw [uIcc_of_le zero_le_one] at hc
  exact of_cont hc
end Reg

namespace Valid
variable (v : Valid a)
include v

lemma omega_ae (hi : i < a.m) :
    ∃ c : ℝ, a.p.ω =ᵐ[volume.restrict (Icc (a.t i) (a.t (i+1)))] fun _ => c := by
  obtain ⟨c,hc⟩ := v.omega hi
  refine ⟨c,?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hc x hx

lemma b_eq (hi : i < a.m) :
    a.p.ω =ᵐ[volume.restrict (Icc (a.t i) (a.t (i+1)))] fun _ => a.b i * a.m := by
  obtain ⟨c,hc⟩ := v.omega_ae hi
  have h : a.b i = (a.t (i+1)-a.t i)*c := by
    refine Eq.trans ?_ (show (∫ _ in a.t i..a.t (i+1), c) = _ by
      rw [intervalIntegral.integral_const,smul_eq_mul])
    apply intervalIntegral.integral_congr_ae_restrict
    rwa [uIoc_of_le (v.t_mono.monotone (Nat.le_succ i)),Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [h,v.width]
  have hm := v.hm
  rwa [show 1/(a.m:ℝ)*c*a.m = c by field_simp]

lemma b_nonneg (hi : i < a.m) : 0 ≤ a.b i :=
  intervalIntegral.integral_nonneg (v.t_mono.monotone (Nat.le_succ _))
    (fun _ hx => v.omega_nonneg (v.cell hi hx))

lemma omega_int : IntervalIntegrable a.p.ω volume 0 1 := by
  have h (k) (hk : k ≤ a.m) : IntervalIntegrable a.p.ω volume 0 (a.t k) := by
    induction k with
    | zero => rw [t_zero]
    | succ k ih =>
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      obtain ⟨c,hc⟩ := v.omega_ae hk
      apply (intervalIntegrable_const (c := c)).congr_ae
      rw [uIoc_of_le (v.t_mono.monotone (Nat.le_succ k)),Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact hc.symm
  simpa only [v.t_end] using h a.m le_rfl

end Valid

namespace Input
variable (s : Input a D ρ Y q)
include s

lemma ext_meas : Measurable (ext ρ) :=
  Antitone.measurable (fun x y h => s.anti (stop_unit x) (stop_unit y)
    (max_le_max le_rfl (min_le_min le_rfl h)))

lemma reg : Reg ρ :=
  Reg.of_global s.ext_meas (fun _ hx => ext_eq hx _) ⟨1,fun _ hx =>
    (abs_of_nonneg (s.prob hx).1).trans_le (s.prob hx).2⟩

lemma wr_int : IntervalIntegrable (fun x => a.p.ω x * ρ x) volume 0 1 := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp s.omega_int
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  have hm : AEMeasurable ρ (volume.restrict (Icc 0 1)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact s.reg.meas
  exact Integrable.mul_bdd (c := 1) hi hm.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (s.prob hx).1]
    exact (s.prob hx).2)

lemma weighted_int (c : ℝ) :
    IntervalIntegrable (fun x => a.p.ω x*(ρ x-c)) volume 0 1 := by
  simp only [mul_sub]
  exact s.wr_int.sub (s.omega_int.mul_const c)

lemma prefix_eq (hx : x ∈ unit) (c : ℝ) :
    (∫ y in (0:ℝ)..x, a.p.ω y*(ρ y-c)) =
      prim (fun y => a.p.ω y*ρ y) x - prim a.p.ω x*c := by
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (subint s.wr_int le_rfl hx.1 hx.2)
    ((subint s.omega_int le_rfl hx.1 hx.2).mul_const c), intervalIntegral.integral_mul_const]
  rfl

end Input
end Sharp.Windows.Grid
