module

public import ProphetSecretary.Proofs.Fixed.RankBound
public import ProphetSecretary.Proofs.Fixed.RankTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}
variable {D : Fn} {i : ℕ}

theorem log_cost (h : F.base) (hi : i ∈ F.labels) (hD : Measurable D) :
    (∫ y, D (F.normalizeMark y) ∂F.logLaw i) =
      F.E.kᵢ i * ∫ y, D y ∂F.logDraw i := by
  have hn : F.logLaw i univ ≠ 0 := by
    intro he
    have hh := log_mass h hi
    rw [measureReal_def,he,ENNReal.toReal_zero] at hh
    exact (rate_pos h hi).ne hh
  rw [Reduction.logDraw,integral_map (normalizeMark_meas F).aemeasurable hD.aestronglyMeasurable,
    normalize,ite_eq_right hn,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    ← measureReal_def,log_mass h hi,mul_inv_cancel_left₀ (rate_pos h hi).ne']

theorem rank_cost (h : F.base) (hc : F.bounded (H F)) (hD : Windows.steps D) :
    (∫ ρ, D (x F ρ) ∂ranks F) =
      ∑' i : F.labels, F.E.kᵢ i * ∫ y, D y ∂F.logDraw i := by
  have hm := (hD.2.comp (normalizeMark_meas F))
  have hi : Integrable (fun y => D (F.normalizeMark y)) F.logTotal := by
    rw [← (mark_map h).map_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable
      (mark_meas h).aemeasurable).mpr (step_int h hc hD)
  have he := integral_map (mark_meas h).aemeasurable
    (μ:=ranks F) (f:=fun y => D (F.normalizeMark y)) hm.aestronglyMeasurable
  rw [(mark_map h).map_eq] at he
  refine he.symm.trans ?_
  unfold Reduction.logTotal at hi ⊢
  rw [integral_sum_measure hi]
  exact tsum_congr fun j => log_cost h j.2 hD.2

theorem single_debit (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F))
    (hD : Windows.steps D) (t : ℕ → Tangent) (hi : i ∈ F.labels)
    (ht : debit F.l F.a F.G (F.E.kᵢ i) D (t i)) :
    F.loss i / F.G - F.E.pᵢ i * F.E.kᵢ i * (∫ y, tangent F t i y ∂F.logDraw i) ≤
      F.E.kᵢ i * ∫ y, D y ∂F.logDraw i := by
  have := logDraw_prob h hi
  have hr := regular prices_continuous h (Or.inl hp)
  have hl := affine_log_loss h hp (bounded h hc) hi
  have hx : ∀ᵐ y ∂F.logDraw i, y ∈ unit :=
    (logDraw_bounded h hi (bounded h hc)).mono fun _ hy =>
      ⟨hy.1.le,hy.2.trans (cap_bound h hc).2⟩
  let L := fun y => F.plan.L F.l (F.E.kᵢ i) y + F.plan.pair F.l (H F) y
  have hL : Integrable L (F.logDraw i) := (L_int h hr hi).add (pair_int h hr hi _)
  have hT := tangent_int h hc t hi
  obtain ⟨K,hK⟩ := step_bound hD
  have hI : Integrable D (F.logDraw i) :=
    Integrable.of_bound hD.2.aestronglyMeasurable K (hx.mono fun _ hy => hK _ hy)
  have hh : (∫ y, F.E.pᵢ i * (L y - tangent F t i y) ∂F.logDraw i) ≤
      ∫ y, D y ∂F.logDraw i := by
    apply integral_mono_ae ((hL.sub hT).const_mul _) hI
    filter_upwards [hx] with y hy
    change F.E.pᵢ i * (L y - tangent F t i y) ≤ D y
    unfold L
    rw [hp.1,← success_eq h hi]
    exact ht.2.2 y hy
  rw [integral_const_mul,integral_sub hL hT] at hh
  have hk := rate_pos h hi
  have hπ := (success_mem h hi).1
  have hg := scale_pos h
  have hb : F.loss i / F.G ≤ F.E.pᵢ i * F.E.kᵢ i * ∫ y, L y ∂F.logDraw i := by
    rw [div_le_iff₀ hg]
    exact ((div_le_iff₀ (by positivity)).mp hl).trans_eq (by unfold L; ring)
  linarith only [hb,mul_le_mul_of_nonneg_left hh hk.le]

theorem loss_minus_gain (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F))
    (hv : Variation F (H F)) (hD : Windows.steps D)
    (ht : ∀ i ∈ F.labels, ∃ t, debit F.l F.a F.G (F.E.kᵢ i) D t) :
    F.lossSum / F.G - F.gain / F.G ≤ ∫ ρ, D (x F ρ) ∂ranks F := by
  let := (Gain.finite h).fintype
  have hex (i : ℕ) : ∃ t, i ∈ F.labels → debit F.l F.a F.G (F.E.kᵢ i) D t := by
    by_cases hi : i ∈ F.labels
    · exact ⟨(ht i hi).choose,fun _ => (ht i hi).choose_spec⟩
    · exact ⟨⟨0,0⟩,fun hh => (hi hh).elim⟩
  let t (i : ℕ) := (hex i).choose
  have ht' (i : ℕ) (hi : i ∈ F.labels) :
      debit F.l F.a F.G (F.E.kᵢ i) D (t i) := (hex i).choose_spec hi
  have hg := gain_le h hp hc hv t (fun i hi => ⟨(ht' i hi).1,(ht' i hi).2.1⟩)
  refine (sub_le_sub le_rfl hg).trans ?_
  rw [Reduction.lossSum,rank_cost h hc hD,tsum_fintype,tsum_fintype,tsum_fintype,
    Finset.sum_div,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => single_debit h hp hc hD t i.2 (ht' _ i.2)

end Sharp.Fixed.Rank
