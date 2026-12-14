module

public import ProphetSecretary.Proofs.Windows.DeductChange

/-! Differentiate the two integrals using their exact secant formulas.
Eliminate the common moving endpoint by the fixed-time constraint. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology

namespace Sharp.Windows.Deduct
open Single


namespace Track
variable {L D Y w : Fn} {r m a t : ℝ} (h : Track L D Y r m)
include h

lemma param {f : ℝ → Fn}
    (hf : ContinuousOn (Function.uncurry f) (unit ×ˢ unit)) :
    ContinuousOn (fun t => ∫ x in (0:ℝ)..Y t, f t x) unit := by
  let g := fun t x => f (clip t) (clip x)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp_continuous ((clip_cont.comp continuous_fst).prodMk (clip_cont.comp continuous_snd))
      (fun _ => ⟨clip_mem _,clip_mem _⟩)
  have he := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hg (h.endpoint_cont.comp_continuous clip_cont clip_mem)
  refine he.continuousOn.congr fun t ht => ?_
  simp only [Function.comp_apply,clip_eq ht]
  apply intervalIntegral.integral_congr
  intro x hx
  unfold g
  rw [clip_eq ht,clip_eq (uIcc_subset_Icc zero (h.mem ht) hx)]

lemma z_joint : ContinuousOn (fun u : ℝ × ℝ => z L D Y u.1 u.2) (unit ×ˢ unit) := by
  have hc : ContinuousOn (fun u : ℝ × ℝ => Y u.1) (unit ×ˢ unit) :=
    h.endpoint_cont.comp continuous_fst.continuousOn (fun _ hu => hu.1)
  have hy : MapsTo (fun u : ℝ × ℝ => Y u.1) (unit ×ˢ unit) unit :=
    fun _ hu => h.mem hu.1
  have hx : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (unit ×ˢ unit) unit := fun _ hu => hu.2
  have he : ContinuousOn (fun u : ℝ × ℝ =>
      1 - (P L (Y u.1) - P L u.2 + u.1 * (P D (Y u.1) - P D u.2))) (unit ×ˢ unit) :=
    continuousOn_const.sub ((((P_cont h.left).comp hc hy).sub
      ((P_cont h.left).comp continuous_snd.continuousOn hx)).add
        (continuous_fst.continuousOn.mul (((P_cont h.diff).comp hc hy).sub
          ((P_cont h.diff).comp continuous_snd.continuousOn hx))))
  exact he.congr (fun _ hu => h.z_eq hu.1 hu.2)

lemma cross_joint (hw : ContinuousOn w unit) (ha : a ∈ unit) :
    ContinuousOn (fun u : ℝ × ℝ => cross L D Y w a u.1 u.2) (unit ×ˢ unit) := by
  have hx : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (unit ×ˢ unit) unit := fun _ hu => hu.2
  exact (hw.comp continuous_snd.continuousOn hx).div
    (((h.z_cont ha).comp continuous_snd.continuousOn hx).mul h.z_joint)
    (fun _ hu => (mul_pos (h.zp ha hu.2) (h.zp hu.1 hu.2)).ne')

lemma part_cont (hw : ContinuousOn w unit) (ha : a ∈ unit) :
    ContinuousOn (part L D Y w a) unit := by
  have hc : ContinuousOn (fun t => P D (Y t)) unit :=
    (P_cont h.diff).comp h.endpoint_cont fun _ ht => h.mem ht
  have hf : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (unit ×ˢ unit) unit := fun _ hu => hu.1
  have hx : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (unit ×ˢ unit) unit := fun _ hu => hu.2
  exact h.param (f := fun t x => cross L D Y w a t x * (P D (Y t) - P D x))
    ((h.cross_joint hw ha).mul ((hc.comp continuous_fst.continuousOn hf).sub
      ((P_cont h.diff).comp continuous_snd.continuousOn hx)))

lemma edge_cont (hw : ContinuousOn w unit) (ha : a ∈ unit) :
    ContinuousWithinAt (edgePart L D Y w a) unit a := by
  have hc := h.param (f := cross L D Y w a) (h.cross_joint hw ha)
  have h₁ := (avg_spec (h.pos _ ha).cont (h.mem ha)).1
  have h₂ := (avg_spec (h.ratio_cont hw ha) (h.mem ha)).1
  exact ((h₁.comp_continuousWithinAt (h.endpoint_cont a ha)).mul (hc a ha)).add
    (h₂.comp_continuousWithinAt (h.endpoint_cont a ha))

lemma edge_eq (hw : ContinuousOn w unit) (ha : a ∈ unit) :
    edgePart L D Y w a a = w (Y a) + 1 * G L D a (Y a) *
      (∫ x in (0:ℝ)..Y a, w x / (ζ (G L D a) 1 (Y a) x)^2) := by
  rw [edgePart,(avg_spec (h.pos _ ha).cont (h.mem ha)).2,
    (avg_spec (h.ratio_cont hw ha) (h.mem ha)).2]
  simp only [cross,z,zeta_end,div_one,pow_two,one_mul,add_comm]

lemma implicit (hw : ContinuousOn w unit) (ha : a ∈ unit) :
    HasDerivWithinAt (cost L D Y w)
      (part L D Y w a a - part L D Y (fun _ => 1) a a *
        (edgePart L D Y w a a / edgePart L D Y (fun _ => 1) a a)) unit a := by
  have hc := h.edge_cont (w := fun _ => 1) continuousOn_const ha
  have hp := (zero_lt_one.trans_le (h.edge_low ha ha le_rfl)).ne'
  let j := fun t => part L D Y w a t - part L D Y (fun _ => 1) a t *
    (edgePart L D Y w a t / edgePart L D Y (fun _ => 1) a t)
  have hj : ContinuousWithinAt j unit a := ((h.part_cont hw ha) a ha).sub
    (((h.part_cont (w := fun _ => 1) continuousOn_const ha) a ha).mul
      ((h.edge_cont hw ha).div hc hp))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs : unit \ {a} ⊆ unit := sdiff_subset
  refine (hj.mono hs).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin,(hc.mono hs).tendsto.eventually_ne hp] with t ht he
  have ht' := ht.1
  have hf := h.change (w := fun _ => 1) continuousOn_const ha ht'
  rw [h.time _ ht',h.time _ ha,sub_self] at hf
  have hta : t - a ≠ 0 := sub_ne_zero.mpr ht.2
  rw [slope_def_field,h.change hw ha ht']
  unfold j
  field_simp
  linear_combination edgePart L D Y w a t * hf

theorem deriv {p : Weights} {g : ℝ} (hp : p.valid g) (ha : a ∈ unit) :
    HasDerivWithinAt (cost L D Y p.H)
      (-(∫ x in (0:ℝ)..Y a, ((K p (G L D a) 1 (Y a) - p.H x)/(ζ (G L D a) 1 (Y a) x)^2) *
        (∫ v in x..Y a, D v))) unit a := by
  have hd := h.implicit (H_cont hp) ha
  have hk : edgePart L D Y p.H a a / edgePart L D Y (fun _ => 1) a a =
      K p (G L D a) 1 (Y a) := by
    rw [h.edge_eq (H_cont hp) ha,h.edge_eq continuousOn_const ha]
    rfl
  rw [hk] at hd
  refine hd.congr_deriv ?_
  have hi {w : Fn} (hw : ContinuousOn w unit) :
      IntervalIntegrable (fun x => cross L D Y w a a x * (P D (Y a) - P D x))
        volume 0 (Y a) :=
    int ((h.cross_cont hw ha ha).mul (continuousOn_const.sub (P_cont h.diff))) zero (h.mem ha)
  rw [part,part,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (hi (H_cont hp)) ((hi continuousOn_const).mul_const _),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [P_sub h.diff (uIcc_subset_Icc zero (h.mem ha) hx) (h.mem ha)]
  unfold cross z
  ring

end Track
end Sharp.Windows.Deduct
