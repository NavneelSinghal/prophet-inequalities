module

public import ProphetSecretary.Proofs.Games.RaiseUpper
public import ProphetSecretary.Proofs.Games.RaiseRival
public import ProphetSecretary.Proofs.Games.RaiseLower
public import ProphetSecretary.Proofs.Games.RaiseTotal
public import ProphetSecretary.Proofs.Games.TrialRestore

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {i j : ℕ} {y : ℝ} {μ : Law}

variable {E : Normal}

theorem setup (h : E.valid) (hi : i ∈ E.G.active) (hy : 0 < y)
    (hs : supports (E.G.law i) y) (hc : 0 < c)
    (hR : 0 < E.G.R (i+1) y) : Setup E.G i y := by
  obtain ⟨he,hj,hf,hb,_,hcal,_⟩ := h
  have hh := hcal.2.2.1 (i+1) (Or.inr ⟨i,hi,rfl⟩) y hy hs
  have hv := Measure.support_subset_of_isClosed (isClosed_Iic (a:=E.G.V))
    (hb.2.2.1 i hi).2 (Cal.support_iff.mp hs)
  rw [hh.1] at hR
  exact ⟨⟨he.1,hj,hf⟩,hb,hi,⟨hy,hv⟩,pos_of_mul_pos_right hR hc.le,
    mul_left_cancel₀ hc.ne' (hh.1.symm.trans hh.2)⟩

theorem bounds (h : Setup G i y) (he : G.Extremal) (hc : c < 1) :
    (1-c) * G.trialSum (G.erased i y) (fun j x => (1-G.meanTime i j x)*G.integratedGain i j x) ≤
      (G.raised i y).V - G.V ∧
    (G.raised i y).V - G.V ≤ (G.law i).real (Iio y) / G.beat i y *
      G.trialSum (G.erased i y) (G.integratedGain i) := by
  obtain ⟨hr,ho,hf⟩ := laws h
  have hp := old_P h ho (fun _ hx => old_rival h ho hx)
  constructor
  · have hl := restore_verified _ _ _ hr
    have hu := mul_le_mul_of_nonneg_left (lower h hr) (sub_nonneg.mpr hc.le)
    rw [P,show (old G i y).J = 1 from h.unit.2.1] at hp
    rw [hp,← he.2.2] at hl
    linarith only [hu,hl]
  · refine (direct h hf).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ h.beat,mul_assoc,mul_comm _ (G.beat i y)]
    exact mul_le_mul_of_nonneg_left (total h hr hf) measureReal_nonneg

end Sharp.PS.Raise
