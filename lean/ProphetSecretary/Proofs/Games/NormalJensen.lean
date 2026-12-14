module

public import ProphetSecretary.Proofs.Games.NormalData

/-! Replacing the low part of label zero by its conditional mean.
Apply Jensen's inequality for the positive part at each trial price. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game Flow Trial

private theorem mean_gain {μ : Law} [IsFiniteMeasure μ] (hi : Integrable id μ)
    {r : ℝ≥0∞} {z : ℝ} (hr : μ univ = r) (hz : r.toReal * z = ∫ x, x ∂μ) (v : ℝ) :
    gain (r • Measure.dirac z) v ≤ gain μ v := by
  have ha : Integrable (fun x => x-v) μ := hi.sub (integrable_const v)
  have hc : Integrable (fun x => pos (x-v)) μ := ha.sup (integrable_const (0:ℝ))
  have hl := integral_mono ha hc (fun _ => le_max_left _ _)
  rw [integral_sub (show Integrable (fun x => x) μ from hi) (integrable_const v),integral_const,smul_eq_mul,measureReal_def,hr] at hl
  rw [gain,integral_smul_measure,integral_dirac,smul_eq_mul,pos,
    mul_max_of_nonneg _ _ ENNReal.toReal_nonneg,mul_zero,mul_sub,hz]
  exact max_le hl (integral_nonneg fun _ => le_max_right _ _)

theorem collapse_le {G : Game} {d a : ℝ} (h : Ready G d) (hd : d < a)
    (hf : (collapse G a).Enlarged) : (collapse G a).V ≤ G.V := by
  have ho := (h.bound.2.2.1 0 h.active).1
  have := ho.1
  let μ := (G.law 0).restrict (Iic a)
  let r := (G.law 0) (Iic a)
  have hr : r ≠ ⊤ := measure_ne_top _ _
  have hp : 0 < r.toReal := ENNReal.toReal_pos (h.near a hd).ne' hr
  have hz : r.toReal * atom G a = ∫ x, x ∂μ := by
    unfold atom Measure.real
    exact mul_div_cancel₀ _ hp.ne'
  have hu : μ univ = r := by simp [μ,r]
  have hi : Integrable id μ := ho.2.2.integrableOn
  have : IsFiniteMeasure (r • Measure.dirac (atom G a)) := ⟨by simp [hr.lt_top]⟩
  have hn : Integrable id (r • Measure.dirac (atom G a)) :=
    (integrable_dirac (f:=id) (by finiteness)).smul_measure hr
  have hs : Shift (collapse G a) G (0+1) μ (r • Measure.dirac (atom G a)) 1 := by
    refine ⟨rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro k hk
      exact (Function.update_of_ne (show k ≠ 0 by omega) _ _).symm
    · simp only [marks,collapse,change,Function.update_self,Floor.reset,μ,r,
        ENNReal.ofReal_one,one_smul]
      rw [add_right_comm,← compl_Ioi (a:=a),Measure.restrict_add_restrict_compl measurableSet_Ioi]
  have hv := Floor.label_gain hf h.ext.1 h.ext.2.1 hi hn h.active hs
  rw [← delta_pay hf.1.choose_spec hf.2.1 _ hi hn] at hv
  refine sub_nonneg.mp (le_trans ?_ hv)
  refine integral_nonneg fun _ => integral_nonneg fun _ => ?_
  split
  · exact sub_nonneg.mpr (mean_gain hi hu hz _)
  · exact le_rfl

end Sharp.PS.Normalize
