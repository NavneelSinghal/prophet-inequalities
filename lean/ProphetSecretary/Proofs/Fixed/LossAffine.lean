module

public import ProphetSecretary.Proofs.Fixed.LossBellman
public import ProphetSecretary.Proofs.Fixed.Durations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Explicit pending and spent prices, fix.tex:213–265. -/

namespace Linear
open Param
variable {l a s t : ℝ}

def pre (l s : ℝ) := delta (l*s)/(l^2*s)
def post (l a s : ℝ) := I l (s-a) + delta (l*a)*exp (-l*(s-a))/(l^2*s)

theorem pre_eq (hl : 0 < l) (hs : s ≤ a) : (affine l a).U s = pre l s := by
  simp only [affine,pos,max_eq_right (sub_nonpos.mpr hs),I,pre,delta]
  by_cases h : s = 0
  · simp [h]
  rw [mul_zero,exp_zero,sub_self,zero_div,zero_mul,add_zero,sub_zero,neg_mul]
  field_simp
  ring

theorem post_eq (hl : 0 < l) (ha : 0 < a) (hs : a ≤ s) :
    (affine l a).U s = post l a s := by
  have he := after_eq hl ha hs
  have hs0 := ha.trans_le hs
  apply mul_left_cancel₀ hl.ne'
  rw [show l*(affine l a).U s = 1 - (1 - delta (l*a)/(l*s))*exp (-l*(s-a)) by linarith]
  unfold post I
  field_simp
  ring

theorem v_sign (hl : 0 < l) : (affine l a).v s ≤ 0 ↔ s ≤ a := by
  change (1-exp (-l*(s-a)))/l ≤ 0 ↔ _
  rw [div_le_iff₀ hl,zero_mul,sub_nonpos,Real.one_le_exp_iff,neg_mul,neg_nonneg,
    ← mul_zero l, mul_le_mul_iff_right₀ hl,sub_nonpos]

theorem v_deriv (hl : 0 < l) (a s : ℝ) :
    HasDerivAt (affine l a).v (1-l*(affine l a).v s) s := by
  convert ((((hasDerivAt_id' s).sub_const a).const_mul (-l)).exp.const_sub 1).div_const l
    using 1
  all_goals try rfl
  simp only [affine,I]
  field_simp
  ring

def slope (l a s : ℝ) := 1-l*(affine l a).U s - gap (affine l a) s

theorem pre_deriv (hl : 0 < l) (hs : 0 < s) (hsa : s ≤ a) :
    HasDerivAt (pre l) (slope l a s) s := by
  have he : HasDerivAt (fun x => delta (l*x)) (l - l * exp (-(l*s))) s := by
    convert (((hasDerivAt_id' s).const_mul l).sub_const 1).add
      (((hasDerivAt_id' s).const_mul l).neg.exp) using 1
    all_goals first | rfl | (simp only [Pi.neg_apply]; ring)
  convert he.fun_div ((hasDerivAt_id' s).const_mul (l^2)) (by dsimp; positivity) using 1
  all_goals try rfl
  rw [slope,gap,pos,max_eq_right ((v_sign hl).mpr hsa),pre_eq hl hsa]
  unfold pre delta
  field_simp
  ring

theorem post_deriv (hl : 0 < l) (ha : 0 < a) (has : a ≤ s) :
    HasDerivAt (post l a) (slope l a s) s := by
  have hs := ha.trans_le has
  have hv : 0 ≤ (affine l a).v s :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sub_nonneg.mpr has)))) hl.le
  have he := (((hasDerivAt_id' s).sub_const a).const_mul (-l)).exp.const_mul (delta (l*a))
  convert (v_deriv hl a s).add (he.fun_div ((hasDerivAt_id' s).const_mul (l^2))
    (by dsimp; positivity)) using 1
  all_goals try rfl
  rw [slope,gap,pos,max_eq_left hv,post_eq hl ha has]
  simp only [affine,post]
  field_simp
  ring

theorem U_deriv (hl : 0 < l) (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (affine l a).U (slope l a s) s := by
  rcases lt_trichotomy s a with hlt | rfl | hgt
  · exact (pre_deriv hl hs hlt.le).congr_of_eventuallyEq
      ((eventually_lt_nhds hlt).mono fun _ ht => pre_eq hl ht.le)
  · have hh : HasDerivWithinAt (affine l s).U (slope l s s) (Iic s) s :=
      (pre_deriv hl hs le_rfl).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ ht => pre_eq hl ht) (pre_eq hl le_rfl)
    have hh' : HasDerivWithinAt (affine l s).U (slope l s s) (Ici s) s :=
      (post_deriv hl hs le_rfl).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ ht => post_eq hl hs ht) (post_eq hl hs le_rfl)
    exact (hh.union hh').hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · exact (post_deriv hl ha hgt.le).congr_of_eventuallyEq
      ((eventually_gt_nhds hgt).mono fun _ ht => post_eq hl ha ht.le)

theorem pre_bounds (hl : 0 < l) (hs : 0 ≤ s) : pre l s ∈ Icc 0 s := by
  rcases hs.eq_or_lt with rfl | h
  · simp [pre]
  obtain ⟨h0,h1⟩ := delta_bounds (mul_pos hl h)
  exact ⟨div_nonneg h0.le (by positivity), (div_le_iff₀ (by positivity : 0 < l^2*s)).mpr
    (by linarith [sq_nonneg (l*s)])⟩

theorem U_cont (hl : 0 < l) (ha : 0 < a) : ContinuousOn (affine l a).U unit := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | h
  · unfold ContinuousWithinAt
    rw [pre_eq hl ha.le,show pre l 0 = 0 by simp [pre]]
    have he : ∀ᶠ t in nhdsWithin (0:ℝ) unit, (affine l a).U t ∈ Icc 0 t := by
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds]
        with t ht ht'
      rw [pre_eq hl ht'.le]; exact pre_bounds hl ht.1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) (he.mono fun _ ht => ht.1)
      (he.mono fun _ ht => ht.2)
  · exact (U_deriv hl ha h).continuousAt.continuousWithinAt


theorem mono (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    MonotoneOn (affine l a).U unit := by
  have hm : MonotoneOn (affine l a).U (Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      ((U_cont hl ha.1).mono (Icc_subset_Icc le_rfl ha.2.le)) ?_ ?_
    · intro u hu'
      rw [interior_Icc] at hu'
      exact (U_deriv hl ha.1 hu'.1).differentiableAt.differentiableWithinAt
    intro u hu'
    rw [interior_Icc] at hu'
    rw [(U_deriv hl ha.1 hu'.1).deriv, slope, gap, pos,
      max_eq_right ((v_sign hl).mpr hu'.2.le),pre_eq hl hu'.2.le,sub_zero,pre,delta]
    have hu0 := hu'.1
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (l*u)) (exp_nonneg (-(l*u)))
    rw [← exp_add,add_neg_cancel,exp_zero] at hh
    field_simp
    linarith only [hh]
  have hm' : MonotoneOn (affine l a).U (Icc a 1) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst'
    · exact le_rfl
    exact (mono_after hl ha.1 hs.1 hst' (by linarith [mul_le_mul_of_nonneg_left ht.2 hl.le])).le
  intro s hs t ht hst
  rcases le_total a s with hle | hge
  · exact hm' ⟨hle,hs.2⟩ ⟨hle.trans hst,ht.2⟩ hst
  rcases le_total t a with hle | hge'
  · exact hm ⟨hs.1,hge⟩ ⟨ht.1,hle⟩ hst
  exact (hm ⟨hs.1,hge⟩ ⟨ha.1.le,le_rfl⟩ hge).trans
    (hm' ⟨le_rfl,ha.2.le⟩ ⟨hge',ht.2⟩ hge')

theorem bellman (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    Bellman (affine l a) l (fun x => 1-l*x) := by
  refine ⟨U_cont hl ha.1, by simp [affine], mono hl hu ha, ?_, ?_, fun _ _ => v_sign hl,
    ?_, by ring, ?_,fun _ hs => U_deriv hl ha.1 hs.1, fun _ _ => v_deriv hl a _⟩
  · intro s _ t _ hst
    unfold affine I
    exact div_le_div_of_nonneg_right (sub_le_sub_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub hst le_rfl) (neg_nonpos.mpr hl.le))) _) hl.le
  · intro s hs
    rcases le_total s a with hle | hge
    · rw [pre_eq hl hle]
      exact ((v_sign hl).mpr hle).trans (pre_bounds hl hs.1).1
    · rw [post_eq hl ha.1 hge,post]
      exact le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (delta_bounds (mul_pos hl ha.1)).1.le (exp_pos _).le)
        (mul_nonneg (sq_nonneg _) hs.1))
  · exact fun _ _ hle => sub_le_sub_left (mul_le_mul_of_nonneg_left hle hl.le) _
  · intro u v _
    simp

end Linear

theorem affine_shape {F : Reduction} (h : F.base) (hp : F.linearPlan) : Shape F := by
  have hl := h.2.2.2.2.2.2.1
  apply shape_of_bellman h (φ := fun x => 1-F.l*x)
  rw [hp.1]
  exact Linear.bellman (by linarith [hl.1]) (by linarith [hl.2]) h.2.2.2.2.2.2.2.1

end Sharp.Fixed.Loss
