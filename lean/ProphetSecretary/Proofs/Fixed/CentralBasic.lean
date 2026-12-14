module

public import ProphetSecretary.Proofs.Fixed.CentralData
public import ProphetSecretary.Proofs.Fixed.RankFinal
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

theorem refLaw (h : F.base) (hz : 0 < z) (hν : raised F.l F.a z F.G ν F.plan) :
    F.referenceLaw ν := by
  obtain ⟨_,hf,hm,hl,⟨B,hB⟩,he,hp⟩ := hν
  rw [← h.2.2.2.2.2.2.2.2.2.1] at hl he hp
  refine ⟨hf,hm,⟨B,?_⟩,he,hp⟩
  filter_upwards [hl,hB] with y hy hb
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (scale_pos h).le hz.le)).trans hy,hb⟩

theorem cap_mem (h : F.base) (hr : centralRange F.l F.a)
    (hc : F.bounded (cap F.l F.a z)) : cap F.l F.a z ∈ Icc 0 1 := by
  constructor
  · have hn : F.labels.Nonempty := by
      by_contra! hne
      have hs := Copy.total_real h univ
      rw [Copy.total_mass h] at hs
      have : IsEmpty F.labels := by rw [hne]; infer_instance
      rw [tsum_empty] at hs
      exact (Gain.l_pos h).ne' hs
    obtain ⟨i,hi⟩ := hn
    have hh := Rank.mean_bounds h hc i hi
    exact hh.1.trans hh.2
  · have hex : (0.545:ℝ) ≤ exp (-F.l) := by linarith [hr.1.2,add_one_le_exp (-F.l)]
    unfold cap Hcap success
    generalize u F.l F.a / (1 - F.l*z) = w
    rw [div_le_iff₀ (by linarith)]
    linarith [le_max_left (0.72 * exp (-F.l)) w]

theorem bounded (h : F.base) (hr : centralRange F.l F.a)
    (hc : F.bounded (cap F.l F.a z)) :
    F.bounded (F.G * cap F.l F.a z) ∧ F.bounded (F.G * 1) := by
  have hh := cap_mem h hr hc
  have hg := h.2.2.2.2.2.2.2.2.1
  constructor
  · exact fun i hi => (hc i hi).mono fun _ hy => hy.trans
      (le_mul_of_one_le_left hh.1 hg)
  · rw [mul_one]
    exact fun i hi => (hc i hi).mono fun _ hy => (hy.trans hh.2).trans hg

theorem variation (hfirst : Gain.FirstOffer) (h : F.base) (hν : F.referenceLaw ν)
    (hb : F.d < F.E.B F.labels 1) (hc : F.bounded (cap F.l F.a z)) :
    Rank.Variation F (cap F.l F.a z) := by
  have hm := (LogPlan.stream Copy.estimate h hν).mono
  have hi := Gain.information hfirst h (Or.inr ⟨ν,hν⟩) hm
  exact Gain.of_information F h (Or.inr ⟨ν,hν⟩) hb _ (Rank.mean_bounds h hc) hi
    (fun _ _ => hm)

theorem loss_bound (h : F.base) (hr : centralRange F.l F.a) (hν : F.referenceLaw ν)
    (hc : F.bounded (cap F.l F.a z)) (hi : i ∈ F.labels) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤
      ∫ x, F.plan.L F.l (F.E.kᵢ i) x + F.plan.pair F.l 1 x ∂F.logDraw i :=
  Loss.log_loss h (Or.inr ⟨ν,hν⟩) (bounded h hr hc).2 hi
    (fun _ hμ => LogPlan.stream Copy.estimate h hμ)

theorem rate_mem (h : F.base) (hi : i ∈ F.labels) : F.E.kᵢ i ∈ Ioc 0 F.l := by
  refine ⟨rate_pos h hi,?_⟩
  rw [← Gain.rate_sum h]
  exact Finset.single_le_sum (fun j hj => (rate_pos h ((Gain.finite h).mem_toFinset.mp hj)).le)
    ((Gain.finite h).mem_toFinset.mpr hi)

theorem choose_tangents (hcomp : Comparison) (h : F.base) (hr : centralRange F.l F.a)
    (hz : reference F.l F.a z) (hs : scale F.l F.a z F.G)
    (hν : raised F.l F.a z F.G ν F.plan) :
    ∃ t : ℕ → Tangent, ∀ i ∈ F.labels, (t i).valid F.l F.a (F.E.kᵢ i) ∧
      Monotone (line F z t i) ∧ ∀ x ∈ unit,
      0.000001 ≤ line F z t i x + credit F.l F.a z x / F.E.pᵢ i -
        F.plan.L F.l (F.E.kᵢ i) x - F.plan.pair F.l 1 x := by
  let t (i : ℕ) := if hi : i ∈ F.labels then
    (hcomp _ _ _ _ hr hz hs _ (rate_mem h hi)).choose else (⟨0,0⟩ : Tangent)
  refine ⟨t,fun i hi => ?_⟩
  obtain ⟨hv,hm,he⟩ := (hcomp _ _ _ _ hr hz hs _ (rate_mem h hi)).choose_spec
  unfold line t
  rw [dite_eq_left hi]
  refine ⟨hv,hm,fun x hx => ?_⟩
  simpa only [Rank.success_eq h hi,credit] using he ν F.plan hν x hx

end Sharp.Fixed.Central
