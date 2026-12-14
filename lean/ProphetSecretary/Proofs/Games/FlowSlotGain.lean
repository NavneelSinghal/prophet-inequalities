module

public import ProphetSecretary.Proofs.Games.Flow
public import ProphetSecretary.Proofs.Games.SlotsEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open ProbabilityTheory Slots


/- The one-slot comparison in the reverse direction of Lemma slots.
A singleton batch has a mark drawn from the normalized stream law.
A batch with two or more marks can contribute at most B. -/

variable {ν : Law} {B x s : ℝ} {m : ℕ}

private theorem normalize_gain [IsFiniteMeasure ν] (x : ℝ) :
    ν.real univ * gain (normalize ν) x = gain ν x := by
  by_cases hn : ν univ = 0
  · rw [Measure.measure_univ_eq_zero.mp hn]
    simp [gain]
  have hp := ENNReal.toReal_pos hn (measure_ne_top ν univ)
  rw [normalize,ite_eq_right hn,gain,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    ← mul_assoc,measureReal_def,mul_inv_cancel₀ hp.ne',one_mul]
  rfl

private theorem slot_one (hν : positiveMarks ν B) (hB : 0 ≤ B) (hx : 0 ≤ x) :
    gain (maxLaw ν) x ≤ exp (-ν.real univ)*gain ν x + B*(ν.real univ^2/2) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  let r := (ν univ).toNNReal
  let P := poissonMeasure r
  let Q := Measure.infinitePi (fun _ : ℕ => uniform.prod (normalize ν))
  let a := ({1} : Set ℕ).indicator (fun _ => (1:ℝ))
  let c := (Ici (2:ℕ)).indicator (fun _ => (1:ℝ))
  let g (y : ℝ) := pos (y-x)
  let f (t : Cloud.Tape) := (t 0).2
  have hp : MeasurePreserving f Q (normalize ν) :=
    measurePreserving_snd.comp (measurePreserving_eval_infinitePi
      (fun _ : ℕ => uniform.prod (normalize ν)) 0)
  have hg : Measurable g := (measurable_id.sub measurable_const).max measurable_const
  have ht : ∀ᵐ y ∂normalize ν, y ≤ B := by
    unfold normalize
    split
    · simpa using hB
    · exact Measure.ae_smul_measure (hν.2.mono fun _ hy => hy.2) _
  have hgB {y : ℝ} (hy : y ≤ B) : g y ≤ B :=
    max_le ((sub_le_self _ hx).trans hy) hB
  have hg' : Integrable g (normalize ν) := by
    refine Integrable.of_bound hg.aestronglyMeasurable B ?_
    filter_upwards [ht] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ g y from le_max_right _ _)]
    exact hgB hy
  have hi : Integrable (fun b : Batch => a b.1 * (g ∘ f) b.2) (P.prod Q) :=
    ((integrable_const _).indicator (measurableSet_singleton _)).mul_prod
      ((hp.integrable_comp hg.aestronglyMeasurable).mpr hg')
  have hj : Integrable (fun b : Batch => c b.1 * B) (P.prod Q) :=
    (show Integrable c P from (integrable_const _).indicator measurableSet_Ici).mul_prod
      (show Integrable (fun _ => B) Q from integrable_const B)
  have hb : ∀ᵐ b ∂P.prod Q, batchMax b ≤ B :=
    (show MeasurePreserving batchMax (P.prod Q) (maxLaw ν) from ⟨measurable_batchMax,rfl⟩
      ).quasiMeasurePreserving.ae (maxLaw_offer hν hB).2
  have he : gain (maxLaw ν) x ≤
      ∫ b, a b.1 * (g ∘ f) b.2 + c b.1 * B ∂P.prod Q := by
    change (∫ y, g y ∂(P.prod Q).map batchMax) ≤ _
    rw [integral_map measurable_batchMax.aemeasurable hg.aestronglyMeasurable]
    refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) (hi.add hj) ?_
    filter_upwards [hb] with b hb'
    change g (batchMax b) ≤ a b.1 * g (f b.2) + c b.1 * B
    by_cases hz : b.1 = 0
    · have h0 : batchMax b = 0 := by simp [batchMax,cloud,hz]
      simp [a,c,hz,g,h0,pos,hx]
    by_cases ho : b.1 = 1
    · have hc : cloud b = {b.2 0} := by ext; simp [cloud,ho]
      have h1 : batchMax b = max 0 (f b.2) := by simp [batchMax,hc,f]
      simp only [h1,g,pos]
      simp [a,c,ho]
      exact (le_total x (f b.2)).imp (fun h => ⟨hx.trans h,h⟩) (fun h => ⟨hx,h⟩)
    have h2 : 2 ≤ b.1 := by omega
    simpa [a,c,ho,h2] using hgB hb'
  have ha : (∫ n, a n ∂P) = exp (-ν.real univ)*ν.real univ := by
    rw [show (∫ n, a n ∂P) = P.real {1} from integral_indicator_one (measurableSet_singleton _)]
    simp [measureReal_def,P,poissonMeasure_singleton,r]
    rw [ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hc : (∫ n, c n ∂P) ≤ ν.real univ^2/2 := by
    rw [show (∫ n, c n ∂P) = P.real (Ici 2) from integral_indicator_one measurableSet_Ici]
    exact poisson_collision r
  have hgQ : (∫ t, (g ∘ f) t ∂Q) = gain (normalize ν) x := by
    change _ = ∫ y, g y ∂normalize ν
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]
    rfl
  rw [integral_add hi hj,integral_prod_mul,integral_prod_mul c (fun _ => B),integral_const,
    probReal_univ,one_smul,ha,hgQ,mul_assoc,normalize_gain,mul_comm _ B] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hB))


private theorem singleton_le {θ : ℝ} : exp (-θ)*θ ≤ 1-exp (-θ) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp θ) (exp_pos (-θ)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  linarith only [hh]

theorem slot_gain (hν : positiveMarks ν B) (hB : 0 ≤ B) (hm : 1 ≤ m)
    (N k : ℕ) (hs : 0 < s) (hx : 0 ≤ x) :
    let θ := ν.real univ / m
    let β := 1-exp (-θ)
    ((k:ℝ)/s) * gain (maxLaw ((m:ℝ≥0∞)⁻¹ • ν)) x ≤
      ((N:ℝ)/m) * gain ν x + B*(max (β*k/s-N*θ) 0 + ((k:ℝ)/s)*(θ^2/2)) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  let θ := ν.real univ / m
  let β := 1-exp (-θ)
  let μ := (m:ℝ≥0∞)⁻¹ • ν
  have hμ : positiveMarks μ B := hν.smul (ENNReal.inv_lt_top.mpr (by positivity))
  have hr : μ.real univ = θ := by simp [μ,θ,measureReal_def,div_eq_inv_mul]
  have hg : gain μ x = gain ν x / m := by
    simp [gain,μ,integral_smul_measure,div_eq_inv_mul]
  have hg0 : 0 ≤ gain ν x := integral_nonneg fun _ => le_max_right _ _
  have hgB : gain ν x ≤ B * ν.real univ := by
    have hu : gain ν x ≤ ∫ _y, B ∂ν := by
      refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) (integrable_const B) ?_
      filter_upwards [hν.2] with y hy
      exact max_le ((sub_le_self y hx).trans hy.2) hB
    rwa [integral_const,smul_eq_mul,mul_comm] at hu
  let C := (k:ℝ)/s * exp (-θ) / m - (N:ℝ)/m
  have hc : C * ν.real univ ≤ β*k/s-N*θ := by
    calc
      _ = (k:ℝ)/s * (exp (-θ)*θ) - N*θ := by unfold C θ; ring
      _ ≤ (k:ℝ)/s * β - N*θ := by
        exact sub_le_sub (mul_le_mul_of_nonneg_left singleton_le (by positivity)) le_rfl
      _ = _ := by ring
  have hh : C * gain ν x ≤ B * max (β*k/s-N*θ) 0 := by
    rcases le_total C 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hg0).trans (mul_nonneg hB (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hgB h).trans
      ((mul_left_comm _ _ _).le.trans
        (mul_le_mul_of_nonneg_left (hc.trans (le_max_left _ _)) hB))
  have ho := slot_one hμ hB hx
  rw [hr,hg] at ho
  refine (mul_le_mul_of_nonneg_left ho (show 0 ≤ (k:ℝ)/s by positivity)).trans ?_
  change _ ≤ (N:ℝ)/m * gain ν x + B*(max (β*k/s-N*θ) 0 + ((k:ℝ)/s)*(θ^2/2))
  unfold C at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end Sharp.PS.Flow
