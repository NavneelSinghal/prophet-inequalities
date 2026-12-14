module

public import ProphetSecretary.Proofs.Games.TrialShift
import ProphetSecretary.Proofs.Games.ProphetLabelLaw
import ProphetSecretary.Proofs.Games.ProphetStream

/-! The three online first variations all change the mark measure of one
source. A label replaces a fraction of its old law, while a stream adds
or removes a finite measure. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial

def First (G : Game) :=
  ∀ (j : ℕ), j ∈ G.indices → ∀ (μ ν : Law) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    Integrable id μ → Integrable id ν → ∀ (F : ℝ → Game), F 0 = G →
    (∀ ε ∈ Ioc (0:ℝ) 1, (F ε).Enlarged ∧ Shift G (F ε) j μ ν ε) →
    HasDerivWithinAt (fun ε => (F ε).V)
      ((∫ x, G.A j x ∂μ) - ∫ x, G.A j x ∂ν) (Ici 0) 0

theorem online {G : Game} (h : G.Enlarged) (hf : First G) : variation G Game.V G.A := by
  constructor
  · intro i hi μ ho hu
    obtain ⟨B,hB⟩ := h.1
    have hl := (hB.2.2.1 i hi).1
    have := ho.1
    have := hl.1
    refine hf (i+1) (Or.inr ⟨i,hi,rfl⟩) μ (G.law i) ho.2.2 hl.2.2
      (fun ε => G.change i (mix (G.law i) μ ε)) ?_ ?_
    · simp [mix,Game.change]
    · intro ε hε
      refine ⟨Prophet.enlarged_mix h hi ho hu ⟨hε.1.le,hε.2⟩,rfl,rfl,?_,fun _ => rfl,?_⟩
      · intro k hk
        exact Function.update_of_ne (show k ≠ i by exact fun he => hk (congrArg Nat.succ he)) _ _
      · simp only [Game.marks,Game.change,Function.update_self,mix]
        rw [add_right_comm,← add_smul,← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) hε.1.le,
          sub_add_cancel,ENNReal.ofReal_one,one_smul]
  · rintro σ ⟨B,hσ⟩
    have : IsFiniteMeasure σ := ⟨hσ.1⟩
    have hm : Integrable id σ := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
      filter_upwards [hσ.2] with x hx
      simpa only [id_eq,norm_eq_abs,abs_of_pos hx.1] using hx.2
    have hj : 0 ∈ G.indices := Or.inl rfl
    constructor
    · have hs (ε : ℝ) (_ : ε ∈ Ioc (0:ℝ) 1) :
          (G.addStream (ENNReal.ofReal ε • σ)).Enlarged ∧
          Shift G (G.addStream (ENNReal.ofReal ε • σ)) 0 σ 0 ε := by
        refine ⟨Prophet.enlarged_add_smul h σ ⟨B,hσ⟩ ε,rfl,rfl,fun _ _ => rfl,
          fun h => (h rfl).elim,?_⟩
        simp [Game.marks,Game.addStream]
      simpa only [integral_zero_measure,sub_zero] using hf 0 hj σ 0 hm (by simp)
        (fun ε => G.addStream (ENNReal.ofReal ε • σ)) (by simp [Game.addStream]) hs
    · intro hle
      have hs (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 1) :
          ({G with ν := G.ν - ENNReal.ofReal ε • σ} : Game).Enlarged ∧
          Shift G {G with ν := G.ν - ENNReal.ofReal ε • σ} 0 0 σ ε := by
        refine ⟨Prophet.enlarged_remove h _,rfl,rfl,fun _ _ => rfl,
          fun h => (h rfl).elim,?_⟩
        have hm : ENNReal.ofReal ε • σ ≤ G.ν := by
          refine le_trans ?_ hle
          intro A
          rw [smul_apply,smul_eq_mul]
          exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hε.2)
        have : IsFiniteMeasure (ENNReal.ofReal ε • σ) :=
          ⟨(hσ.smul ENNReal.ofReal_lt_top).1⟩
        simp [Game.marks,Measure.sub_add_cancel_of_le hm]
      simpa only [integral_zero_measure,zero_sub] using hf 0 hj 0 σ (by simp) hm
        (fun ε => {G with ν := G.ν - ENNReal.ofReal ε • σ}) (by simp) hs

end Sharp.PS.Trial
