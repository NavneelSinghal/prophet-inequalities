module

public import ProphetSecretary.Proofs.Games.Play
public import ProphetSecretary.Proofs.Games.SlotsBounded
public import ProphetSecretary.Proofs.Games.SlotsStream
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuity of prices for finite streams, needed for the measurability
of the stream thresholds in fix.tex:174–190. As in at.tex's time-slope
argument, separate the change in running reward from the additional
stream arrivals when the remaining horizon is enlarged. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal NNReal Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B : ℝ}

theorem bounded_setJ (h : G.bounded B) {J : ℝ} (hJ : 0 ≤ J) :
    ({G with J := J} : Game).bounded B := ⟨h.1, hJ, h.2.2⟩

private theorem le_V_setJ (h : G.bounded B) {J : ℝ} (hJ : 0 ≤ J) :
    G.V ≤ ({G with J := J} : Game).V + |G.J - J| := by
  let F : Game := {G with J := J}
  have hF := bounded_setJ h hJ
  have := sample_prob h
  refine csSup_le ⟨_, wait, G.wait_legal, rfl⟩ ?_
  rintro _ ⟨p,hp,rfl⟩
  apply le_trans _ (add_le_add_left (value_le_V hF (show F.Legal p from hp)) _)
  rw [← sub_le_iff_le_add']
  change (∫ z, G.score (G.play p z) ∂uniform.prod G.sample) -
    (∫ z, F.score (G.play p z) ∂uniform.prod G.sample) ≤ _
  have hi : Integrable (fun z => F.score (G.play p z)) (uniform.prod G.sample) :=
    integrable_score (G := F) hF (show F.Legal p from hp)
  rw [← integral_sub (integrable_score h hp) hi]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  have hμ : (uniform.prod G.sample).real univ = 1 := by simp
  apply le_trans _ (show |G.J - J| * (uniform.prod G.sample).real univ ≤ |G.J - J|
    by rw [hμ, mul_one])
  apply norm_integral_le_of_norm_le_const
  have he := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
  filter_upwards [he.ae (times_ae h)] with z hz
  have ht : elapsed (G.play p z) ∈ Icc (0:ℝ) 1 := by
    rcases G.play_mem_or_expiry p z with hm|hm
    · exact ⟨le_min zero_le_one (hz _ hm).1.le, min_le_left _ _⟩
    · rw [hm]; norm_num [elapsed, expiry]
  rw [Real.norm_eq_abs, show G.score (G.play p z) - F.score (G.play p z) =
    (G.J-J)*elapsed (G.play p z) by simp only [F, score]; ring,
    abs_mul, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (abs_nonneg _) ht.2

theorem V_setJ (h : G.bounded B) {J : ℝ} (hJ : 0 ≤ J) :
    |G.V - ({G with J := J} : Game).V| ≤ |G.J-J| := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (le_V_setJ h hJ)
  · rw [abs_sub_comm G.J]
    exact sub_le_iff_le_add'.mpr (le_V_setJ (bounded_setJ h hJ) h.2.1)

/-- The perturbation estimate for adding an independent stream. -/
def StreamEstimate : Prop :=
  ∀ (G : Game) (ν : Law) (B : ℝ), G.bounded B → positiveMarks ν B → G.bonus = 0 →
    |(G.addStream ν).V - G.V| ≤ (B+G.J)*ν.real univ

private theorem price_increment (hadd : StreamEstimate) (h : G.bounded B)
    (hν : positiveMarks G.ν B) (hb : G.bonus = 0) (S : Set ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |G.v S t-G.v S s| ≤ (G.J + (B+G.J)*G.ν.real univ)*(t-s) := by
  let F := G.subset S s
  let H := F.addStream (ENNReal.ofReal (t-s) • G.ν)
  have hF := bounded_subset h S (show s ∈ Icc (0:ℝ) 1 from ⟨hs, hst.trans ht⟩)
  have hσ := hν.smul (ENNReal.ofReal_lt_top (r := t-s))
  have hH := bounded_addStream hF hσ
  have hμ : ENNReal.ofReal s • G.ν + ENNReal.ofReal (t-s) • G.ν =
      ENNReal.ofReal t • G.ν := by
    rw [← add_smul, ← ENNReal.ofReal_add hs (sub_nonneg.mpr hst), add_sub_cancel]
  have hEq : G.subset S t = {H with J := t*G.J} := by
    simp only [H, F, subset, addStream, hμ]
  have hstream := hadd F _ B hF hσ hb
  have hr : (ENNReal.ofReal (t-s) • G.ν).real univ = (t-s)*G.ν.real univ := by
    simp [measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  rw [hr] at hstream
  have hc : B+F.J ≤ B+G.J :=
    add_le_add_right (mul_le_of_le_one_left h.2.1 (hst.trans ht)) B
  have h₁ : |H.V-F.V| ≤ (B+G.J)*((t-s)*G.ν.real univ) :=
    hstream.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg (sub_nonneg.mpr hst)
      measureReal_nonneg))
  have h₂ : |(G.subset S t).V - H.V| ≤ (t-s)*G.J := by
    rw [abs_sub_comm, hEq, sub_mul, ← abs_of_nonneg (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right hst h.2.1)), abs_sub_comm (t*G.J)]
    exact V_setJ hH (mul_nonneg (hs.trans hst) h.2.1)
  exact (abs_sub_le _ H.V _).trans ((add_le_add h₂ h₁).trans (by ring_nf; exact le_rfl))

theorem continuous_price (h : G.Enlarged) (hν : G.ν univ < ⊤)
    (S : Set ℕ) : ContinuousOn (G.v S) (Icc 0 1) := by
  have hadd : StreamEstimate := fun _ _ _ h hν hb => V_addStream h hν hb
  obtain ⟨⟨B,hB⟩, hb, hzero⟩ := h
  have hm : positiveMarks G.ν B := by
    have hz : ∀ᵐ x ∂G.ν, x ≠ 0 := by simpa [ae_iff] using hzero
    refine ⟨hν, ?_⟩
    filter_upwards [hB.2.2.2.1, hz] with x hx hx'
    exact ⟨lt_of_le_of_ne hx.1 hx'.symm, hx.2⟩
  let C : ℝ≥0 := ⟨G.J + (B+G.J)*G.ν.real univ,
    add_nonneg hB.2.1 (mul_nonneg (add_nonneg hB.1 hB.2.1) measureReal_nonneg)⟩
  suffices LipschitzOnWith C (G.v S) (Icc 0 1) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact price_increment hadd hB hm hb S ht.1 h hs.2
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr h)]
    exact price_increment hadd hB hm hb S hs.1 h ht.2

end Sharp.Game
