module

public import ProphetSecretary.FreeOrder
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology

namespace Sharp.FO.Cert

def X (r : ℝ) := (1+r)*exp (-r)

lemma X_bounds {r : ℝ} (hr : 0 ≤ r) : X r ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold X; positivity, ?_⟩
  rw [X, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _), add_comm]
  exact add_one_le_exp _

lemma t₀_bounds {r : ℝ} (hr : 0 ≤ r) : t₀ r ∈ Icc (0:ℝ) 1 := by
  change 1-X r ∈ Icc (0:ℝ) 1
  exact ⟨sub_nonneg.mpr (X_bounds hr).2, sub_le_self _ (X_bounds hr).1⟩

def f (g r : ℝ) := exp (-r) * kernelP g (t₀ r)

lemma den_pos {g r : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    0 < 1-g*t₀ r :=
  sub_pos.mpr ((mul_le_of_le_one_right hg.1.le (t₀_bounds hr).2).trans_lt hg.2)

lemma f_bounds {g b r : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) (h : g ≤ b) (hb : b < 1)
    (hr : 0 ≤ r) : f g r ∈ Icc (0:ℝ) (exp (-r) * (b/(1-b))) := by
  refine ⟨mul_nonneg (exp_pos _).le (div_nonneg hg.1.le (den_pos hg hr).le), ?_⟩
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact div_le_div₀ (hg.1.le.trans h) h (sub_pos.mpr hb)
    (sub_le_sub_left ((mul_le_of_le_one_right hg.1.le (t₀_bounds hr).2).trans h) _)

lemma f_meas (g : ℝ) : AEStronglyMeasurable (f g) (volume.restrict (Ioi 0)) := by
  unfold f kernelP t₀
  fun_prop

lemma f_int {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) : IntegrableOn (f g) (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).mul_const (g/(1-g))).mono' (f_meas g) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have b := f_bounds hg le_rfl hg.2 (le_of_lt (mem_Ioi.mp hr))
  rw [Real.norm_of_nonneg b.1]
  exact b.2

lemma J_cont {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ContinuousOn J (Icc a b) := by
  refine continuousOn_of_dominated (F := f) (fun x _ => f_meas x) ?_
    ((integrableOn_exp_neg_Ioi 0).mul_const (b/(1-b))) ?_
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have H := f_bounds (g := x) ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩ hx.2 hb
      (le_of_lt (mem_Ioi.mp hr))
    rw [Real.norm_of_nonneg H.1]
    exact H.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    apply continuousOn_const.mul
    apply continuousOn_id.div (by fun_prop)
    exact fun x hx => (den_pos (g := x) ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
      (le_of_lt (mem_Ioi.mp hr))).ne'

lemma J_strict : StrictMonoOn J (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  have hi := (integrableOn_exp_neg_Ioi 0).mul_const (y-x)
  have he : (fun r => exp (-r) * (y-x)) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun r => f y r - f x r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' := le_of_lt (mem_Ioi.mp hr)
    have px := den_pos hx hr'
    have py := den_pos hy hr'
    have z := (t₀_bounds hr').1
    unfold f kernelP
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [div_sub_div _ _ py.ne' px.ne']
    rw [show y*(1-x*t₀ r) - (1-y*t₀ r)*x = y-x by ring]
    apply (le_div_iff₀ (mul_pos py px)).mpr
    apply mul_le_of_le_one_right (sub_nonneg.mpr h.le)
    exact (mul_le_of_le_one_right py.le (sub_le_self _ (mul_nonneg hx.1.le z))).trans
      (sub_le_self _ (mul_nonneg hy.1.le z))
  have hh := integral_mono_ae hi ((f_int hy).sub (f_int hx)) he
  simp only [Pi.sub_apply] at hh
  rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul,
      integral_sub (f_int hy) (f_int hx)] at hh
  exact sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr h) hh)

/-- Continuity and strict increase give the unique root, as in free-order.tex:102–111. -/
theorem root_of_signs (J_lowerEndpoint : J 0.74544032 < 1)
    (J_upperEndpoint : 1 < J 0.74544034) : root ∈ Ioo (0.74544032:ℝ) 0.74544034 ∧ J root = 1 ∧
    ∀ g ∈ Ioo (0:ℝ) 1, J g = 1 → g = root := by
  obtain ⟨x, hx, hxJ⟩ := intermediate_value_Ioo
    (show (0.74544032:ℝ) ≤ 0.74544034 by norm_num)
    (J_cont (by norm_num) (by norm_num)) ⟨J_lowerEndpoint, J_upperEndpoint⟩
  have hx' : x ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by norm_num) hx.1, lt_trans hx.2 (by norm_num)⟩
  have unique : ∀ g ∈ Ioo (0:ℝ) 1, J g = 1 → g = x :=
    fun _ hg h => J_strict.injOn hg hx' (h.trans hxJ.symm)
  have eq : {g ∈ Ioo (0:ℝ) 1 | J g = 1} = {x} := by
    ext g
    exact ⟨fun h => unique g h.1 h.2, fun h => (mem_singleton_iff.mp h).symm ▸ ⟨hx',hxJ⟩⟩
  rw [root, eq, csInf_singleton]
  exact ⟨hx, hxJ, unique⟩

end Sharp.FO.Cert
