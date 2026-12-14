module

public import ProphetSecretary.Proofs.Windows.DeductCut

/-! Exact changes of the two constant-tail integrals, before taking a derivative. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology

namespace Sharp.Windows.Deduct
open Single


def clip (x : ℝ) := max 0 (min 1 x)

lemma clip_mem (x : ℝ) : clip x ∈ unit :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma clip_eq {x : ℝ} (hx : x ∈ unit) : clip x = x := by
  rw [clip,min_eq_right hx.2,max_eq_right hx.1]

lemma clip_cont : Continuous clip := by unfold clip; fun_prop

def P (w : Fn) (x : ℝ) := ∫ y in (0:ℝ)..x, w y
def avg (w : Fn) (x : ℝ) := dslope (P (w ∘ clip)) x

variable {w : Fn} {x y : ℝ}

lemma int (hw : ContinuousOn w unit) (hx : x ∈ unit) (hy : y ∈ unit) :
    IntervalIntegrable w volume x y :=
  (hw.mono (uIcc_subset_Icc hx hy)).intervalIntegrable

lemma zero : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
lemma one : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩

lemma P_cont (hw : ContinuousOn w unit) : ContinuousOn (P w) unit := by
  have hh := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 0) (b := 1) (f := w) (by rw [uIcc_of_le zero_le_one]; exact hw.integrableOn_Icc)
  rw [uIcc_of_le zero_le_one] at hh
  exact hh

lemma P_sub (hw : ContinuousOn w unit) (hx : x ∈ unit) (hy : y ∈ unit) :
    P w y - P w x = ∫ z in x..y, w z :=
  intervalIntegral.integral_interval_sub_left (int hw zero hy) (int hw zero hx)

lemma avg_spec (hw : ContinuousOn w unit) (hx : x ∈ unit) :
    ContinuousAt (avg w x) x ∧ avg w x x = w x := by
  have hc := hw.comp_continuous clip_cont clip_mem
  have hd : HasDerivAt (P (w ∘ clip)) ((w ∘ clip) x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨continuousAt_dslope_same.mpr hd.differentiableAt,?_⟩
  rw [avg,dslope_same,hd.deriv,Function.comp_apply,clip_eq hx]

lemma avg_eq (hw : ContinuousOn w unit) (hx : x ∈ unit) (hy : y ∈ unit) :
    (y - x) * avg w x y = ∫ z in x..y, w z := by
  rw [avg,← smul_eq_mul,sub_smul_dslope,P_sub
    (hw.comp_continuous clip_cont clip_mem).continuousOn hx hy]
  exact intervalIntegral.integral_congr fun z hz => by
    rw [Function.comp_apply,clip_eq (uIcc_subset_Icc hx hy hz)]

lemma avg_lower (hw : ContinuousOn w unit) (hx : x ∈ unit) (hy : y ∈ unit)
    (hyx : y ≤ x) {a : ℝ} (ha : ∀ z ∈ Icc y x, a ≤ w z) : a ≤ avg w x y := by
  rcases hyx.eq_or_lt with rfl|h
  · rw [(avg_spec hw hx).2]
    exact ha _ ⟨le_rfl,le_rfl⟩
  have hl := intervalIntegral.integral_mono_on h.le intervalIntegrable_const (int hw hy hx) ha
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_symm (f := w),
      ← avg_eq hw hx hy] at hl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith

def G (L D : Fn) (t x : ℝ) := L x + t * D x
def z (L D Y : Fn) (t : ℝ) := ζ (G L D t) 1 (Y t)
def cost (L D Y w : Fn) (t : ℝ) := ∫ x in (0:ℝ)..Y t, w x / z L D Y t x
def cross (L D Y w : Fn) (a t x : ℝ) := w x / (z L D Y a x * z L D Y t x)
def part (L D Y w : Fn) (a t : ℝ) :=
  ∫ x in (0:ℝ)..Y t, cross L D Y w a t x * (P D (Y t) - P D x)
def edgePart (L D Y w : Fn) (a t : ℝ) :=
  avg (G L D a) (Y a) (Y t) * (∫ x in (0:ℝ)..Y t, cross L D Y w a t x) +
  avg (fun x => w x / z L D Y a x) (Y a) (Y t)

structure Track (L D Y : Fn) (r m : ℝ) : Prop where
  left : ContinuousOn L unit
  diff : ContinuousOn D unit
  pos : ∀ t ∈ unit, Positive (G L D t) 1 (Y t)
  mp : 0 < m
  lower : ∀ t ∈ unit, m ≤ z L D Y t 0
  time : ∀ t ∈ unit, cost L D Y (fun _ => 1) t = r

namespace Track
variable {L D Y : Fn} {r m a t : ℝ} (h : Track L D Y r m)
include h

lemma mem (ht : t ∈ unit) : Y t ∈ unit := (h.pos _ ht).hy

lemma G_int (ht : t ∈ unit) (hx : x ∈ unit) :
    (∫ u in x..Y t, G L D t u) =
    P L (Y t) - P L x + t * (P D (Y t) - P D x) := by
  unfold G
  rw [P_sub h.left hx (h.mem ht),P_sub h.diff hx (h.mem ht),
    intervalIntegral.integral_add (int h.left hx (h.mem ht))
      ((int h.diff hx (h.mem ht)).const_mul t),intervalIntegral.integral_const_mul]

lemma z_eq (ht : t ∈ unit) (hx : x ∈ unit) :
    z L D Y t x = 1 - (P L (Y t) - P L x + t * (P D (Y t) - P D x)) := by
  rw [z,ζ,one_mul,h.G_int ht hx]

lemma z_low (ht : t ∈ unit) (hx : x ∈ unit) : m ≤ z L D Y t x := by
  apply (h.lower _ ht).trans
  unfold z ζ
  rw [one_mul,one_mul,← P_sub (h.pos _ ht).cont zero (h.mem ht),
    ← P_sub (h.pos _ ht).cont hx (h.mem ht)]
  have he := P_sub (h.pos _ ht).cont zero hx
  have hl := intervalIntegral.integral_nonneg (μ := volume) (f := G L D t)
    hx.1 (fun _ hu => ((h.pos _ ht).pos _ (Icc_subset_Icc le_rfl hx.2 hu)).le)
  linarith

lemma zp (ht : t ∈ unit) (hx : x ∈ unit) : 0 < z L D Y t x :=
  h.mp.trans_le (h.z_low ht hx)

lemma z_cont (ht : t ∈ unit) : ContinuousOn (z L D Y t) unit := by
  refine ContinuousOn.congr (f := fun x => 1 - (P L (Y t) - P L x + t * (P D (Y t) - P D x))) (continuousOn_const.sub
    ((continuousOn_const.sub (P_cont h.left)).add
      (continuousOn_const.mul (continuousOn_const.sub (P_cont h.diff))))) ?_
  exact fun _ hx => h.z_eq ht hx

lemma ratio_cont (hw : ContinuousOn w unit) (ht : t ∈ unit) :
    ContinuousOn (fun x => w x / z L D Y t x) unit :=
  hw.div (h.z_cont ht) fun _ hx => (h.zp ht hx).ne'

lemma cross_cont (hw : ContinuousOn w unit) (ha : a ∈ unit) (ht : t ∈ unit) :
    ContinuousOn (cross L D Y w a t) unit :=
  hw.div ((h.z_cont ha).mul (h.z_cont ht))
    fun _ hx => (mul_pos (h.zp ha hx) (h.zp ht hx)).ne'

lemma z_change (ha : a ∈ unit) (ht : t ∈ unit) (hx : x ∈ unit) :
    z L D Y a x - z L D Y t x =
    (t - a) * (P D (Y t) - P D x) + (Y t - Y a) * avg (G L D a) (Y a) (Y t) := by
  rw [avg_eq (h.pos _ ha).cont (h.mem ha) (h.mem ht),h.z_eq ha hx,h.z_eq ht hx]
  unfold G
  rw [intervalIntegral.integral_add (int h.left (h.mem ha) (h.mem ht))
    ((int h.diff (h.mem ha) (h.mem ht)).const_mul a),intervalIntegral.integral_const_mul,
    ← P_sub h.left (h.mem ha) (h.mem ht),← P_sub h.diff (h.mem ha) (h.mem ht)]
  ring

lemma change (hw : ContinuousOn w unit) (ha : a ∈ unit) (ht : t ∈ unit) :
    cost L D Y w t - cost L D Y w a =
      (t-a) * part L D Y w a t + (Y t-Y a) * edgePart L D Y w a t := by
  have ha' := h.mem ha
  have ht' := h.mem ht
  have hw' := h.ratio_cont hw ha
  have hc := h.cross_cont hw ha ht
  have he : cost L D Y w t - (∫ x in (0:ℝ)..Y t, w x / z L D Y a x) =
      (t-a) * part L D Y w a t + ((Y t-Y a) * avg (G L D a) (Y a) (Y t)) *
        ∫ x in (0:ℝ)..Y t, cross L D Y w a t x := by
    have hc' : ContinuousOn
        (fun x => cross L D Y w a t x * (P D (Y t) - P D x)) unit :=
      hc.mul (continuousOn_const.sub (P_cont h.diff))
    rw [cost,part,← intervalIntegral.integral_sub
      (int (h.ratio_cont hw ht) zero ht') (int hw' zero ht'),
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((int hc' zero ht').const_mul _)
        ((int hc zero ht').const_mul _)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx' := uIcc_subset_Icc zero ht' hx
    calc
      _ = (z L D Y a x - z L D Y t x) * cross L D Y w a t x := by
        unfold cross
        have h₁ := (h.zp ha hx').ne'
        have h₂ := (h.zp ht hx').ne'
        field_simp
      _ = _ := by rw [h.z_change ha ht hx']; ring
  have hf := avg_eq hw' ha' ht'
  rw [← intervalIntegral.integral_interval_sub_left (int hw' zero ht') (int hw' zero ha')] at hf
  unfold cost at *
  unfold edgePart
  linarith only [he,hf]

lemma edge_low (ha : a ∈ unit) (ht : t ∈ unit) (hle : Y t ≤ Y a) :
    1 ≤ edgePart L D Y (fun _ => 1) a t := by
  have hp := h.pos _ ha
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (avg_lower hp.cont hp.hy (h.mem ht) hle fun _ hx =>
      (hp.pos _ (Icc_subset_Icc (h.mem ht).1 hp.hy.2 hx)).le)
      (intervalIntegral.integral_nonneg (h.mem ht).1 fun _ hx =>
        one_div_nonneg.mpr (mul_pos (h.zp ha ((h.pos _ ht).sub hx))
          (h.zp ht ((h.pos _ ht).sub hx))).le)
  · apply avg_lower (h.ratio_cont continuousOn_const ha) hp.hy (h.mem ht) hle
    intro x hx
    have hx' : x ∈ Icc 0 (Y a) := ⟨(h.mem ht).1.trans hx.1,hx.2⟩
    apply (le_div_iff₀ (hp.zpos x hx')).mpr
    rw [one_mul]
    exact (zeta_mono hp.cont (fun z hz => (hp.pos z hz).le) hp.hb hp.hy
      hx' (right_mem_Icc.mpr hp.hy.1) hx.2).trans_eq (zeta_end _ _ _)

lemma endpoint_cont : ContinuousOn Y unit := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (P_cont h.diff)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 zero)
  have hm := h.mp
  let B := (1/(m*m)) * (C+C)
  have hb : 0 ≤ B := by unfold B; positivity
  have hh (t a) (ht : t ∈ unit) (ha : a ∈ unit) (hle : Y t ≤ Y a) :
      dist (Y t) (Y a) ≤ B * dist t a := by
    have hp : |part L D Y (fun _ => 1) a t| ≤ B := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
      · intro x hx
        have hx' := uIcc_subset_Icc zero (h.mem ht) (uIoc_subset_uIcc hx)
        rw [norm_mul,cross,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr
          (mul_pos (h.zp ha hx') (h.zp ht hx')))]
        exact mul_le_mul (one_div_le_one_div_of_le (mul_pos hm hm)
          (mul_le_mul (h.z_low ha hx') (h.z_low ht hx') hm.le (h.zp ha hx').le))
          ((norm_sub_le _ _).trans (add_le_add (hC _ (h.mem ht)) (hC _ hx')))
          (norm_nonneg _) (by positivity)
      · rw [sub_zero,abs_of_nonneg (h.mem ht).1]
        exact mul_le_of_le_one_right hb (h.mem ht).2
    have he := h.change (w := fun _ => 1) continuousOn_const ha ht
    rw [h.time _ ht,h.time _ ha,sub_self] at he
    have he' := congrArg abs (eq_neg_of_add_eq_zero_right he.symm)
    rw [abs_mul,abs_neg,abs_mul] at he'
    rw [Real.dist_eq,Real.dist_eq,mul_comm B]
    exact (le_mul_of_one_le_right (abs_nonneg _) ((h.edge_low ha ht hle).trans (le_abs_self _))).trans
      (he'.le.trans (mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨B,hb⟩) ?_).continuousOn
  intro t ht a ha
  rcases le_total (Y t) (Y a) with hta|hat
  · exact hh _ _ ht ha hta
  · rw [dist_comm,dist_comm t]
    exact hh _ _ ha ht hat

end Track
end Sharp.Windows.Deduct
