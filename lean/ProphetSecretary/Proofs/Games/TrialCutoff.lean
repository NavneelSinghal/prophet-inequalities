module

public import ProphetSecretary.Proofs.Games.TrialCutoffLower
public import ProphetSecretary.Proofs.Games.TrialCutoffUpper
public import ProphetSecretary.Proofs.Games.TrialCutoffTotal
import Mathlib.Tactic.Linarith

/-! The cutoff inequality, cap.tex:163–263. We truncate only the weights
used in the inequality, leaving the sample law and continuation prices fixed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS
namespace Cutoff

variable {E : Normal} {δ : ℝ}

private theorem scale {x : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    ∃ r ∈ Icc (0:ℝ) 1, r*x = min δ x := by
  rcases le_or_gt x δ with h|h
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [one_mul,min_eq_right h]⟩
  have hp := hδ.trans_lt h
  exact ⟨δ/x,⟨div_nonneg hδ hx,(div_le_one hp).mpr h.le⟩,by rw [div_mul_cancel₀ _ hp.ne',min_eq_left h.le]⟩

private theorem finite_budget (h : E.valid) (hδ : δ ∈ Icc 0 (min E.d (1/2)))
    (S : Finset E.ordinary.active) :
    ∃ b : Budget E, b.fits δ ∧
      b.total = min δ (stream E δ + ∑ i ∈ S, weight E δ i) := by
  let F : Finset ℕ := S.map (Function.Embedding.subtype (· ∈ E.ordinary.active))
  have hs : (F : Set ℕ) ⊆ E.ordinary.active := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have he : ∑ i ∈ F, weight E δ i = ∑ i ∈ S, weight E δ i := Finset.sum_map _ _ _
  have hn := fun i hi => weight_nonneg h hδ i (hs hi)
  have hp : 0 ≤ stream E δ + ∑ i ∈ F, weight E δ i :=
    add_nonneg (stream_nonneg h hδ) (Finset.sum_nonneg hn)
  obtain ⟨r,hr,hr'⟩ := scale hp hδ.1
  rw [mul_add,Finset.mul_sum] at hr'
  have hu := hr'.le.trans (min_le_left _ _)
  let b : Budget E := ⟨F,hs,fun i => r*weight E δ i,r*stream E δ,
    fun i hi => mul_nonneg hr.1 (hn i hi),mul_nonneg hr.1 (stream_nonneg h hδ),
    hu.trans (le_min_iff.mp hδ.2).1⟩
  refine ⟨b,⟨hu,mul_le_of_le_one_left (stream_nonneg h hδ) hr.2,
    fun i hi => mul_le_of_le_one_left (hn i hi) hr.2⟩,?_⟩
  rw [← he]
  exact hr'

theorem upper (h : E.valid) (hd : E.d ≤ 1) (hδ : δ ∈ Icc 0 (min E.d (1/2)))
    (hK : δ + E.rate*(E.d+δ)/2 ≤ E.KO) :
    E.cutoffTime ≤ E.d*(1-δ)+max E.d (1/2)*δ^2 := by
  let t (S : Finset E.ordinary.active) := min δ (stream E δ + ∑ i ∈ S, weight E δ i)
  have ht : Tendsto t atTop (𝓝 δ) := by
    have hu := (summable_weight h hδ).hasSum
    have hl := (tendsto_const_nhds (x := δ)).min (hu.const_add (stream E δ))
    rw [min_eq_left (total h hδ hK)] at hl
    exact hl
  refine ge_of_tendsto (((tendsto_const_nhds.sub ht).const_mul E.d).add
      ((ht.pow 2).const_mul (max E.d (1/2)))) (.of_forall fun S => ?_)
  obtain ⟨b,hb,he⟩ := finite_budget h hδ S
  have hu := b.time_bound h hd hδ hb
  rw [he] at hu
  exact hu

end Cutoff

theorem cutoff_verified (E : Normal) (h : E.valid) (hd : E.d ≤ 1) (δ : ℝ)
    (hδ : δ ∈ Icc 0 (min E.d (1/2))) (hK : δ + E.rate*(E.d+δ)/2 ≤ E.KO) :
    c*E.q ≤ E.cutoffTime ∧ E.cutoffTime ≤ E.d*(1-δ)+max E.d (1/2)*δ^2 :=
  ⟨Cutoff.lower h,Cutoff.upper h hd hδ hK⟩

end Sharp.PS
