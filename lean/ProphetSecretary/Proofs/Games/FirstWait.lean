module

public import ProphetSecretary.Proofs.Games.FirstWaitBase
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.FirstReach

/-! Running reward and the expiry term for ps/cap.tex, Lemma lem:first.
The remaining time is the variable of integration in the generating function. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.First
open Game

variable {G : Game} {B : ℝ} {E : Normal} {S : Set ℕ} {s : ℝ}

theorem elapsed_reach (h : G.bounded B) (hf : G.finiteCount) :
    (∫ z, elapsed (G.play firstPositive z) ∂uniform.prod G.sample) =
      ∫ y in (0:ℝ)..1, G.sample.real (reach G (1-y)) := by
  have := sample_prob h
  have hp := measurePreserving_snd (μ := uniform) (ν := G.sample)
  rw [elapsed_survival h hf]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  refine Eq.trans (measureReal_congr ?_)
    (hp.measureReal_preimage (reach_meas G (1-y)).nullMeasurableSet)
  filter_upwards [hp.quasiMeasurePreserving.ae (finite_above h le_rfl hf),
    hp.quasiMeasurePreserving.ae (times_distinct h)] with z hz hi
  exact reached_iff G z hz hi (sub_le_self _ hy.1)

theorem expiry_reach (h : G.bounded B) (hf : G.finiteCount) :
    prob (uniform.prod G.sample) (fun z => G.play firstPositive z = expiry) =
      G.sample.real (reach G 1) := by
  have := sample_prob h
  have hp := measurePreserving_snd (μ := uniform) (ν := G.sample)
  refine Eq.trans (measureReal_congr ?_)
    (hp.measureReal_preimage (reach_meas G 1).nullMeasurableSet)
  exact play_expiry_iff h hf

theorem elapsed_of_reach (h : E.G.finiteUnit) (hs : s ∈ Ioc (0:ℝ) 1)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, (E.G.subset S s).sample.real (reach (E.G.subset S s) (1-y)) =
      (E.generating S s 1)⁻¹ * E.generating S s y) :
    let F := E.G.subset S s
    (∫ z, elapsed (F.play firstPositive z) ∂uniform.prod F.sample) =
      (E.generating S s 1)⁻¹ * ∫ z in (0:ℝ)..1, E.generating S s z := by
  dsimp only
  obtain ⟨B,hB⟩ := h.1.1
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hf : (E.G.subset S s).finiteCount := (E.G.intensity_subset S hs' _).trans_lt h.2.2
  rw [elapsed_reach (bounded_subset hB S hs') hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact hp

theorem expiry_of_reach (h : E.G.finiteUnit) (hs : s ∈ Ioc (0:ℝ) 1)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, (E.G.subset S s).sample.real (reach (E.G.subset S s) (1-y)) =
      (E.generating S s 1)⁻¹ * E.generating S s y) :
    let F := E.G.subset S s
    prob (uniform.prod F.sample) (fun z => F.play firstPositive z = expiry) =
      (E.generating S s 1)⁻¹ := by
  dsimp only
  obtain ⟨B,hB⟩ := h.1.1
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hf : (E.G.subset S s).finiteCount := (E.G.intensity_subset S hs' _).trans_lt h.2.2
  rw [expiry_reach (bounded_subset hB S hs') hf]
  simpa [Normal.generating] using hp 0 ⟨le_rfl,zero_le_one⟩

theorem elapsed_eq (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    let F := E.G.subset S s
    (∫ z, elapsed (F.play firstPositive z) ∂uniform.prod F.sample) =
      (E.generating S s 1)⁻¹ * ∫ z in (0:ℝ)..1, E.generating S s z :=
  elapsed_of_reach h hs (fun _ hy => reach_prob h hS hs hl hy)

theorem expiry_eq (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    let F := E.G.subset S s
    prob (uniform.prod F.sample) (fun z => F.play firstPositive z = expiry) =
      (E.generating S s 1)⁻¹ :=
  expiry_of_reach h hs (fun _ hy => reach_prob h hS hs hl hy)

end Sharp.PS.First
