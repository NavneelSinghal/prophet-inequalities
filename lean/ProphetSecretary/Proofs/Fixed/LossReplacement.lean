module

public import ProphetSecretary.Proofs.Fixed.LossRanks
public import ProphetSecretary.Proofs.Games.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Survival and the one-draw expression of fix.tex:791–799. -/

attribute [local instance] uniform_prob
variable {F : Reduction} {i : ℕ}

theorem qual_le (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (a : Pair) :
    qual F i a ≤ F.E.pᵢ i := by
  have := draw_prob h hi
  rw [qual_draw h hr hi]
  exact mul_le_of_le_one_right (success_mem h hi).1.le
    (unit_mean (μ := F.draw i) (duration_mem F a)).2

theorem survive_lower (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (a : Pair) :
    exp (F.E.kᵢ i - F.l) ≤ survive F (F.labels \ {i}) a := by
  have hf : F.labels.Finite := h.2.2.1.subset fun _ hj => hj.1
  let := (show (F.labels \ {i}).Finite from hf.sdiff).fintype
  rw [← F.q_without h i hi, survive, tprod_fintype, tprod_fintype]
  exact Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (success_mem h j.2.1).2.le)
    fun j _ => sub_le_sub_left (qual_le h hr j.2.1 a) 1

def single (F : Reduction) (i : ℕ) (x : ℝ) (a : Pair) :=
  live F.plan a * (pos (x - W F a) * (θ F i - duration F a x +
    (1-exp (F.E.kᵢ i-F.l))*pos (duration F a x - θ F i)))

theorem single_meas (hr : Regular F) (i : ℕ) : Measurable (Function.uncurry (single F i)) := by
  have hd := (duration_meas hr).comp (measurable_snd.prodMk measurable_fst)
    (α := ℝ × Pair)
  exact ((live_meas F.plan).comp measurable_snd).mul
    (((measurable_fst.sub ((W_meas hr).comp measurable_snd)).max measurable_const).mul
      ((measurable_const.sub hd).add (measurable_const.mul
        ((hd.sub measurable_const).max measurable_const))))

private theorem sign_compare {l b t s : ℝ} (hl : 0 ≤ l) (hls : l ≤ s) (hs : s ≤ 1) :
    s*(t-b) ≤ t-b + (1-l)*pos (b-t) ∧
    ‖t-b + (1-l)*pos (b-t)‖ ≤ ‖t‖ + ‖b‖ := by
  unfold pos
  rcases le_total b t with hb | ht
  · rw [max_eq_right (sub_nonpos.mpr hb),mul_zero,add_zero]
    exact ⟨mul_le_of_le_one_left (sub_nonneg.mpr hb) hs,norm_sub_le _ _⟩
  rw [max_eq_left (sub_nonneg.mpr ht), show t-b + (1-l)*(b-t) = l*(t-b) by ring,norm_mul]
  have hh := norm_le (x := l) ⟨hl,hls.trans hs⟩
  exact ⟨mul_le_mul_of_nonpos_right hls (sub_nonpos.mpr ht),
    (mul_le_of_le_one_left (norm_nonneg _) hh).trans (norm_sub_le _ _)⟩

theorem diagonal_le (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (x : ℝ) (a : Pair) :
    kernel F i a (x,x) ≤ single F i x a ∧
    ‖single F i x a‖ ≤ pos (x + F.d / F.G)*(‖θ F i‖+1) := by
  have hh := sign_compare (b := duration F a x) (t := θ F i) (exp_pos _).le
    (survive_lower h hr hi a) (survive_mem h hr sdiff_subset a).2
  unfold kernel weight single
  simp only [min_self]
  constructor
  · have hl : 0 ≤ live F.plan a := by unfold live ind; split <;> simp
    rw [mul_assoc, ← sub_mul, mul_comm (pos _), ← mul_assoc (survive _ _ _) ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh.1
      (le_max_right _ _)) hl
  · rw [norm_mul,norm_mul]
    refine le_trans (mul_le_of_le_one_left (by positivity) (ind_norm _)) ?_
    exact mul_le_mul (pos_bound h hr a le_rfl)
      (hh.2.trans (add_le_add le_rfl (norm_le (duration_mem F a x))))
        (norm_nonneg _) (le_max_right _ _)

theorem single_int (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (x : ℝ) :
    Integrable (single F i x) timeLaw :=
  Integrable.of_bound ((single_meas hr i).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
    (Eventually.of_forall fun a => (diagonal_le h hr hi x a).2)

theorem L_eq (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (x : ℝ) :
    F.plan.L F.l (F.E.kᵢ i) x = ∫ a, single F i x a ∂timeLaw := by
  apply average_eq (single_int h hr hi x)
  intro z t ht
  simp only [single,W_eq ht,duration_eq ht,θ]

theorem L_int (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    Integrable (F.plan.L F.l (F.E.kᵢ i)) (F.logDraw i) := by
  have := logDraw_prob h hi
  obtain ⟨B,hB,hcut⟩ := tail_cutoff h hi
  have he : F.plan.L F.l (F.E.kᵢ i) = fun x => ∫ a, single F i x a ∂timeLaw :=
    funext (L_eq h hr hi)
  rw [he]
  refine Integrable.of_bound (int_meas (single_meas hr i)).aestronglyMeasurable
    (pos (F.normalizeMark B + F.d / F.G)*(‖θ F i‖+1)) ?_
  filter_upwards [logDraw_le h hi hB (hcut _ le_rfl).2] with x hx
  have hb := norm_integral_le_of_norm_le_const (μ := timeLaw)
    (Eventually.of_forall fun a => (diagonal_le h hr hi x a).2)
  rw [probReal_univ,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (max_le_max (add_le_add_left hx _) le_rfl) (by positivity))


theorem measurable_length (hr : Regular F) :
    Measurable F.plan.r ∧ Measurable F.plan.h := by
  have hh (f : Fn) (z : ℝ) (hf : ∀ t ∈ Icc (0:ℝ) 1, F.plan.W z t = f (1-t)) :
      Measurable (fun x => ∫ t in (0:ℝ)..1, ind (f t < x)) := by
    have he (x : ℝ) : (∫ t in (0:ℝ)..1, ind (f t < x)) = duration F (z,1) x := by
      rw [duration_eq (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩),Schedule.b]
      have h' := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun s => ind (f s < x)) 1
      rw [sub_self,sub_zero] at h'
      rw [← h',intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [hf t (Ioc_subset_Icc_self ht)]
    simp_rw [he]
    exact (duration_meas hr).comp (measurable_const.prodMk measurable_id)
  constructor
  · apply hh F.plan.U (-1)
    intro t ht
    rw [Schedule.W,ite_eq_left (show t < 1 - -1 by linarith [ht.2])]
  · apply hh F.plan.v 1
    intro t ht
    rw [Schedule.W,ite_eq_right (show ¬t < 1 - 1 by linarith [ht.1])]

theorem pair_bounds (h : F.base) {H y : ℝ} (hy : 0 ≤ y) :
    F.plan.pair F.l H y ∈ Icc 0 (F.l/240 + pos H) := by
  have hl : 0 ≤ F.l := le_trans (by norm_num) h.2.2.2.2.2.2.1.1
  have ha := h.2.2.2.2.2.2.2.1
  change F.plan.α ∈ Ioo (0:ℝ) 1 at ha
  have ha0 := ha.1
  have ha1 := ha.2
  have hh : 0 ≤ F.plan.h y := by
    rw [Schedule.h,intervalIntegral.integral_of_le zero_le_one]
    apply integral_nonneg
    intro s
    change 0 ≤ ind (F.plan.v s < y)
    unfold ind
    split <;> simp
  have h0 : 0 ≤ pos H := le_max_right _ _
  have hx : pos (H-y) ∈ Icc 0 (pos H) :=
    ⟨le_max_right _ _,max_le_max (sub_le_self _ hy) le_rfl⟩
  have hm : pos (1/2-F.plan.h y) ∈ Icc 0 (1/2) :=
    ⟨le_max_right _ _,max_le (by linarith) (by norm_num)⟩
  have hn : pos (1/2-F.plan.α) ∈ Icc 0 (1/2) :=
    ⟨le_max_right _ _,max_le (by linarith) (by norm_num)⟩
  have hc : (1-F.plan.α^2)/2 ∈ Icc (0:ℝ) (1/2) := by constructor <;> nlinarith
  unfold Schedule.pair
  split
  · exact ⟨le_rfl,by positivity⟩
  apply And.intro
  · exact add_nonneg (by positivity) (mul_nonneg hx.1 (add_nonneg
      (mul_nonneg hc.1 hm.1) (by positivity)))
  · apply add_le_add le_rfl
    apply le_trans _ hx.2
    exact mul_le_of_le_one_right hx.1 (by
      nlinarith [mul_le_mul hc.2 hm.2 hm.1 (by norm_num : (0:ℝ) ≤ 1/2),
        sq_le_sq₀ hn.1 (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr hn.2])

theorem pair_int (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (H : ℝ) :
    Integrable (F.plan.pair F.l H) (F.logDraw i) := by
  have := logDraw_prob h hi
  have hm : Measurable (F.plan.pair F.l H) := by
    obtain ⟨hr',hh⟩ := measurable_length hr
    unfold Schedule.pair pos
    apply Measurable.ite (measurableSet_le measurable_const hr') measurable_const
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (F.l/240+pos H) ?_
  filter_upwards [logDraw_pos h hi] with y hy
  obtain ⟨h0,h1⟩ := pair_bounds (H := H) h hy.le
  exact (Real.norm_of_nonneg h0).trans_le h1

end Sharp.Fixed.Loss
