module

public import ProphetSecretary.Proofs.Fixed.CentralBasic
public import ProphetSecretary.Proofs.Fixed.CentralCredit
public import ProphetSecretary.Proofs.Fixed.CentralScalar
public import ProphetSecretary.Proofs.Fixed.CentralTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {ν : Law} {z : ℝ} {i : ℕ}
open Loss

theorem per_mark (h : F.base) (hr : centralRange F.l F.a) (hz : 0 < z)
    (hν : F.referenceLaw ν) (hc : F.bounded (cap F.l F.a z))
    (t : ℕ → Tangent) (hi : i ∈ F.labels)
    (ht : ∀ x ∈ unit, 0.000001 ≤ line F z t i x +
      credit F.l F.a z x / F.E.pᵢ i - F.plan.L F.l (F.E.kᵢ i) x - F.plan.pair F.l 1 x) :
    0.000001 * (F.E.pᵢ i * F.E.kᵢ i) + F.loss i / F.G ≤
      F.E.pᵢ i * F.E.kᵢ i * (∫ y, line F z t i y ∂F.logDraw i) +
      F.E.kᵢ i * ∫ y, credit F.l F.a z y ∂F.logDraw i := by
  let μ := F.logDraw i
  have : IsProbabilityMeasure μ := logDraw_prob h hi
  have hreg := regular prices_continuous h (Or.inr ⟨ν,hν⟩)
  let L := fun y => F.plan.L F.l (F.E.kᵢ i) y + F.plan.pair F.l 1 y
  have hL : Integrable L μ := (L_int h hreg hi).add (pair_int h hreg hi 1)
  have hT : Integrable (line F z t i) μ :=
    Rank.line_int (Rank.logDraw_int h hi (bounded h hr hc).1) _ _ _ _ _ _ _
  have hK := credit_int h hz (C₁_anti h).intervalIntegrable hi
  have hπ := (success_mem h hi).1
  have hk := rate_pos h hi
  have hG := scale_pos h
  have he : (∫ y, 0.000001 + L y ∂μ) ≤
      ∫ y, line F z t i y + credit F.l F.a z y / F.E.pᵢ i ∂μ := by
    refine integral_mono_ae ((integrable_const _).add hL) (hT.add (hK.div_const _)) ?_
    filter_upwards [logDraw_bounded h hi (bounded h hr hc).2] with y hy
    change 0.000001 + (F.plan.L F.l (F.E.kᵢ i) y + F.plan.pair F.l 1 y) ≤
      line F z t i y + credit F.l F.a z y / F.E.pᵢ i
    linarith only [ht y ⟨hy.1.le,hy.2⟩]
  rw [integral_add (integrable_const _) hL,integral_const,probReal_univ,one_smul,
    integral_add hT (hK.div_const _),integral_div] at he
  have hl : F.loss i / F.G ≤ F.E.pᵢ i * F.E.kᵢ i * ∫ y, L y ∂μ := by
    rw [div_le_iff₀ hG]
    exact ((div_le_iff₀ (by positivity)).mp (loss_bound h hr hν hc hi)).trans_eq (by
      unfold L μ; ring)
  refine (add_le_add le_rfl hl).trans ?_
  rw [mul_comm (0.000001:ℝ),← mul_add]
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hπ.le hk.le)).trans_eq ?_
  unfold μ
  field_simp

theorem combined (hfirst : Gain.FirstOffer) (hcomp : Comparison) (h : F.base)
    (hr : centralRange F.l F.a) (hz : reference F.l F.a z) (hs : scale F.l F.a z F.G)
    (hν : raised F.l F.a z F.G ν F.plan)
    (hb : F.d < F.E.B F.labels 1) (hc : F.bounded (cap F.l F.a z)) :
    0.000001 * (∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i) + F.lossSum / F.G ≤
      F.gain / F.G + ∑' i : F.labels, F.E.kᵢ i * ∫ y, credit F.l F.a z y ∂F.logDraw i := by
  let := (Gain.finite h).fintype
  obtain ⟨t,ht⟩ := choose_tangents hcomp h hr hz hs hν
  have hp := refLaw h hz.1 hν
  have hv := variation hfirst h hp hb hc
  have hm := (LogPlan.stream Copy.estimate h hp).mono
  have hg := Rank.gain_of_tangents h (Or.inr ⟨ν,hp⟩) hm (bounded h hr hc).1 hv t true
    (fun i hi => ⟨(ht i hi).1,(ht i hi).2.1⟩)
    (fun i hi => tangent_lower h hr hp hc t hi (ht i hi).1)
  refine le_trans ?_ (add_le_add hg le_rfl)
  simp only [Reduction.lossSum,tsum_fintype,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => per_mark h hr hz.1 hp hc t i.2 (ht i i.2).2.2

end Sharp.Fixed.Central
