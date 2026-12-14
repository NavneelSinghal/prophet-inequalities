module

public import ProphetSecretary.Proofs.Fixed.LossAffine
public import ProphetSecretary.Proofs.Fixed.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Stream prices in fix.tex:178–193. The same proof as for the affine
plan applies once the first-arrival Bellman equations and elementary
value comparisons for the restricted game are available. -/

variable {F : Reduction} {ν : Law} {H : ℝ} {i : ℕ}

def drift (F : Reduction) (ν : Law) (x : ℝ) :=
  (1 + ∫ y, pos (y-F.d-F.G*x) ∂ν) / F.G

structure StreamInput (F : Reduction) (ν : Law) : Prop where
  cont : ContinuousOn F.plan.U unit
  mono : MonotoneOn F.plan.U unit
  spent : MonotoneOn F.plan.v unit
  order : ∀ s ∈ unit, F.plan.v s ≤ F.plan.U s
  pending : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => t * F.plan.U t)
    (s * drift F ν (F.plan.U s) + pos (F.plan.v s)) s
  used : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt F.plan.v (drift F ν (F.plan.v s)) s

theorem drift_int (hν : F.referenceLaw ν) (x : ℝ) :
    Integrable (fun y => pos (y-F.d-F.G*x)) ν := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  obtain ⟨B,hB⟩ := hν.2.2.1
  refine Integrable.of_bound (C := pos (B-F.d-F.G*x))
    ((((measurable_id.sub measurable_const).sub measurable_const).max
      measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hB] with y hy
  unfold pos
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_sub (sub_le_sub hy.2 le_rfl) le_rfl) le_rfl

theorem drift_one (h : F.base) (hν : F.referenceLaw ν) : drift F ν 0 = 1 := by
  obtain ⟨_,hB⟩ := hν.2.2.1
  have he : (∫ y, pos (y-F.d-F.G*0) ∂ν) = ∫ y, y-F.d ∂ν := by
    apply integral_congr_ae
    filter_upwards [hB] with y hy
    simp [pos,max_eq_left (sub_nonneg.mpr hy.1)]
  rw [drift,he,← hν.2.2.2.1,div_self (scale_pos h).ne']

theorem drift_anti (h : F.base) (hν : F.referenceLaw ν) : Antitone (drift F ν) := by
  intro x y hxy
  unfold drift
  apply div_le_div_of_nonneg_right _ (scale_pos h).le
  exact add_le_add le_rfl (integral_mono (drift_int hν _) (drift_int hν _)
    (fun _ => max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (scale_pos h).le) _) le_rfl))

theorem drift_lip (h : F.base) (hν : F.referenceLaw ν) :
    Monotone (fun u => drift F ν u + F.l*u) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  intro x y hxy
  have h0 := mul_le_mul_of_nonneg_left hxy (scale_pos h).le
  have hh : (∫ z, pos (z-F.d-F.G*x) ∂ν) ≤ ∫ z,
      pos (z-F.d-F.G*y) + (F.G*y - F.G*x) ∂ν := by
    apply integral_mono (drift_int hν x) ((drift_int hν y).add (integrable_const _))
    intro z
    apply max_le
    · change z-F.d-F.G*x ≤ pos (z-F.d-F.G*y) + (F.G*y-F.G*x)
      unfold pos
      linarith only [le_max_left (z-F.d-F.G*y) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr h0)
  rw [integral_add (drift_int hν y) (integrable_const _),integral_const,hν.2.1,smul_eq_mul] at hh
  have hg := scale_pos h
  simp only [drift]
  field_simp
  linarith only [hh]

theorem stream_shape (h : F.base) (hν : F.referenceLaw ν) (hb : StreamInput F ν) :
    Shape F := by
  apply shape_of_bellman h (φ := drift F ν)
  refine ⟨hb.cont,hν.2.2.2.2.1,hb.mono,hb.spent,hb.order,
    fun s hs => (hν.2.2.2.2.2.2 s ⟨hs.1,hs.2.le⟩).2.2,drift_anti h hν,
    drift_one h hν,drift_lip h hν,?_,hb.used⟩
  intro s hs
  have he : F.plan.U =ᶠ[nhds s] (fun t => t * F.plan.U t / t) :=
    (eventually_gt_nhds hs.1).mono fun t ht => (mul_div_cancel_left₀ _ ht.ne').symm
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (hb.pending s hs).fun_div (hasDerivAt_id' s) hs.1.ne' using 1
  unfold gap
  have hs0 := hs.1
  field_simp
  ring

theorem prices_continuous : PriceContinuity :=
  fun _ hG hν _ S _ => (Game.continuous_price hG hν S).mono Ioc_subset_Icc_self

theorem affine_log_loss (h : F.base) (hp : F.linearPlan)
    (hb : F.bounded (F.G*H)) (hi : i ∈ F.labels) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤
      ∫ x, F.plan.L F.l (F.E.kᵢ i) x + F.plan.pair F.l H x ∂F.logDraw i :=
  log_of_shape h (regular prices_continuous h (Or.inl hp)) (affine_shape h hp) hi hb

theorem log_loss (h : F.base) (hp : F.standard)
    (hb : F.bounded (F.G*H)) (hi : i ∈ F.labels)
    (stream : ∀ ν, F.referenceLaw ν → StreamInput F ν) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤
      ∫ x, F.plan.L F.l (F.E.kᵢ i) x + F.plan.pair F.l H x ∂F.logDraw i := by
  apply log_of_shape h (regular prices_continuous h hp) _ hi hb
  rcases hp with hl | ⟨ν,hν⟩
  · exact affine_shape h hl
  · exact stream_shape h hν (stream ν hν)

end Sharp.Fixed.Loss
