module

public import ProphetSecretary.Proofs.Fixed.LossReplacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Symmetrization in fix.tex. The only remaining integrand
depends on the differences in the durations and in the positive parts. -/

attribute [local instance] uniform_prob
variable {F : Reduction} {i : ℕ}

theorem duration_mono (hr : Regular F) (a : Pair) : Monotone (duration F a) := by
  have hm (x : ℝ) : Integrable (fun u =>
      if u ≤ a.2 then ind (W F (a.1,u) < x) else 0) uniform := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall ?_)
    · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
        (ind_meas (measurableSet_lt
          ((W_meas hr).comp (measurable_const.prodMk measurable_id)) measurable_const))
          measurable_const).aestronglyMeasurable
    · intro u; split
      · exact ind_norm _
      · simp
  intro x y hxy
  apply integral_mono (hm x) (hm y)
  intro u
  by_cases hu : u ≤ a.2
  · by_cases hh : W F (a.1,u) < x
    · simp [hu,hh,hh.trans_le hxy,ind]
    · simp [hu,hh,ind]; split <;> simp
  · simp [hu]

def error (F : Reduction) (i : ℕ) (x y : ℝ) (a : Pair) :=
  weight F i a * ((duration F a x - duration F a y - 1/2) *
    (pos (x - W F a) - pos (y - W F a)))

theorem error_int (h : F.base) (hr : Regular F) (i : ℕ) (x y : ℝ) :
    Integrable (error F i x y) timeLaw := by
  have hd (x : ℝ) := (duration_meas hr).comp (measurable_id.prodMk
    (measurable_const (a := x)))
  have hp (x : ℝ) : Integrable (fun a => pos (x - W F a)) timeLaw :=
    Integrable.of_bound ((measurable_const.sub (W_meas hr)).max
      measurable_const).aestronglyMeasurable _
      (Eventually.of_forall fun a => pos_bound h hr a le_rfl)
  refine ((hp x).sub (hp y) |>.bdd_mul (c := 2)
    (((hd x).sub (hd y)).sub measurable_const).aestronglyMeasurable ?_).bdd_mul
      (weight_meas h hr i).aestronglyMeasurable
      (Eventually.of_forall fun a => norm_le (weight_mem h hr i a))
  filter_upwards with a
  obtain ⟨hx0,hx1⟩ := duration_mem F a x
  obtain ⟨hy0,hy1⟩ := duration_mem F a y
  change ‖duration F a x - duration F a y - 1/2‖ ≤ 2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem ordered (h : F.base) (hr : Regular F) (hi : i ∈ F.labels)
    {x y : ℝ} (hyx : y ≤ x) (a : Pair) :
    kernel F i a (x,y) ≤ single F i y a ∧
    kernel F i a (x,y) + kernel F i a (y,x) ≤ single F i y a + single F i x a + error F i x y a := by
  have h1 := (diagonal_le h hr hi y a).1
  have h2 := (diagonal_le h hr hi x a).1
  have hw := (weight_mem h hr i a).1
  have hb := duration_mono hr a hyx
  have hu : pos (y-W F a) ≤ pos (x-W F a) := max_le_max (sub_le_sub hyx le_rfl) le_rfl
  have ht : 1/2 ≤ θ F i := le_add_of_nonneg_right (div_nonneg (rate_pos h hi).le (by norm_num))
  simp only [kernel, error, min_eq_right hyx, min_eq_left hyx, min_self] at *
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right hb (le_max_right _ _))) hw) h1
  · linarith only [h1,h2,mul_nonneg hw (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu))]

/-- The remaining two deterministic estimates are the pending-clock
and rejected-clock calculations in Lemma fix:logloss of ps/fix.tex. -/
def PairEstimate (F : Reduction) (i : ℕ) (H : ℝ) : Prop :=
  ∀ x ∈ Ioc (0:ℝ) H, ∀ y ∈ Ioc (0:ℝ) H, y ≤ x →
    (∫ a, error F i x y a ∂timeLaw) ≤ F.plan.pair F.l H y

theorem log_of_estimate (h : F.base) (hr : Regular F) (hi : i ∈ F.labels)
    {H : ℝ} (hb : F.bounded (F.G*H)) (hp : PairEstimate F i H) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤
      ∫ x, F.plan.L F.l (F.E.kᵢ i) x + F.plan.pair F.l H x ∂F.logDraw i := by
  have := draw_prob h hi
  have := logDraw_prob h hi
  let K := fun xy => ∫ a, kernel F i a xy ∂timeLaw
  let J := F.plan.pair F.l H
  let L := F.plan.L F.l (F.E.kᵢ i)
  have hk : Integrable K (draws F i) := (kernel_integrable h hr hi).integral_prod_right
  have hki (xy : Pair) : Integrable (fun a => kernel F i a xy) timeLaw :=
    Integrable.of_bound ((kernel_meas h hr i).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
      (Eventually.of_forall fun a => kernel_bound h hr i a xy le_rfl)
  have hlj : Integrable (fun xy => L xy.2 + J xy.2) (draws F i) := ((L_int h hr hi).add (pair_int h hr hi H)).comp_snd (F.draw i)
  have hd : Integrable (fun xy => K xy - (L xy.2 + J xy.2)) (draws F i) := hk.sub hlj
  have hpair : ∀ x ∈ Ioc (0:ℝ) H, ∀ y ∈ Ioc (0:ℝ) H, y ≤ x →
      K (x,y) - (L y + J y) ≤ 0 ∧ K (x,y) - (L y + J y) + (K (y,x) - (L x + J x)) ≤ 0 := by
    intro x hx y hy hyx
    have hh : K (x,y) ≤ L y := (integral_mono (hki _) (single_int h hr hi y)
      (fun a => (ordered h hr hi hyx a).1)).trans_eq (L_eq h hr hi y).symm
    have hsum : K (x,y) + K (y,x) ≤ L y + L x + (∫ a, error F i x y a ∂timeLaw) := by
      unfold K L
      have sy := single_int h hr hi y
      have sx := single_int h hr hi x
      rw [L_eq h hr hi y,L_eq h hr hi x,← integral_add (hki _) (hki _),
        ← integral_add sy sx,← integral_add (f := fun a => single F i y a + single F i x a) (sy.add sx) (error_int h hr i x y)]
      exact integral_mono ((hki _).add (hki _)) ((sy.add sx).add (error_int h hr i x y))
        fun a => (ordered h hr hi hyx a).2
    have hjx : 0 ≤ J x := (pair_bounds h hx.1.le).1
    have hjy : 0 ≤ J y := (pair_bounds h hy.1.le).1
    have he : (∫ a, error F i x y a ∂timeLaw) ≤ J y := hp x hx y hy hyx
    constructor <;> linarith only [hh,hsum,hjx,hjy,he]
  have he := by_ranks h hi hb hd hpair
  rw [integral_sub hk hlj, draws, integral_fun_snd (fun y => L y + J y),probReal_univ,one_smul] at he
  apply le_trans (pair_regular _ h hr _ hi)
  rw [pair_eq h hr hi, integral_integral_swap (kernel_integrable h hr hi)]
  exact sub_nonpos.mp he

end Sharp.Fixed.Loss
