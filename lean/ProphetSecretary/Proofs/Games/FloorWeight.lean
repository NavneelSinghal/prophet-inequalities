module

public import ProphetSecretary.Proofs.Games.FloorRestore
public import ProphetSecretary.Proofs.Games.FloorProphet
public import ProphetSecretary.Proofs.Games.FloorSupport

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

variable {i : ℕ}

def weight (G : Game) (j : ℕ) (b : ℝ) := G.α j * fraction G j b

def Spare (G : Game) : Prop := ∃ i ∈ G.active, G.α (i+1) ≤ 1.00001 * G.α 0

def Universal := ∀ G : Game, G.Enlarged → c * G.P ≤ G.V

theorem frac_nonneg (G : Game) (j : ℕ) (b : ℝ) : 0 ≤ fraction G j b := by
  cases j with
  | zero => exact zero_le_one
  | succ i => exact measureReal_nonneg

theorem cdf (h : G.Extremal) (hj : j ∈ G.indices) (b : ℝ) :
    p G b = fraction G j b * H G j b := by
  obtain ⟨B,hb⟩ := h.1.1
  rcases hj with rfl | ⟨i,hi,rfl⟩
  · simp [p,fraction,H,rivals,M]
  · exact cdf_eq hb hi

theorem weight_bounds (h : G.CompactGame) (hc : G.calibrated) (hm : Small.Means G)
    (hb : 0 < b) (ha : Accurate G b) (hj : j ∈ G.indices) (hx : x ∈ Ioc 0 b)
    (hs : supports (G.marks j) x) :
    0.99999 * weight G j x * x ≤ c*G.K₀*p G x ∧
    c*G.K₀*p G x ≤ 1.00001 * weight G j x * x := by
  have hd := ha G (self_low h hm hb) j hj x hx
  have hr : G.R j x = c * H G j x := (hc.2.2.1 j hj x hx.1 hs).2
  rw [hr] at hd
  rw [cdf h.1 hj,weight]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hd.1 (frac_nonneg G j x)]
  · linarith only [mul_le_mul_of_nonneg_left hd.2.1 (frac_nonneg G j x)]

theorem cheap (h : G.Extremal) (hd : Spare G) (hj : j ∈ G.indices) (b : ℝ) :
    ∃ i ∈ G.active, weight G (i+1) b ≤ 1.00001 * weight G j b := by
  rcases hj with rfl | ⟨i,hi,rfl⟩
  · obtain ⟨i,hi,ha⟩ := hd
    have := (h.1.1.choose_spec.2.2.1 i hi).1.1
    refine ⟨i,hi,?_⟩
    simp only [weight,fraction,mul_one]
    exact (mul_le_of_le_one_right (Small.alpha_le h.1 (i+1)).1
      (show (G.law i).real (Iic b) ≤ 1 from
        (measureReal_mono (subset_univ _)).trans (by simp))).trans ha
  · refine ⟨i,hi,?_⟩
    have hn : 0 ≤ weight G (i+1) b :=
      mul_nonneg (Small.alpha_le h.1 _).1 (frac_nonneg _ _ _)
    linarith

theorem comparison (hu : Universal) (h : G.CompactGame) (hc : G.calibrated)
    (hm : Small.Means G) (hd : Spare G) (hb : b ∈ Ioc 0 c) (ha : Accurate G b)
    (hj : j ∈ G.indices) :
    2 * c*G.K₀*b*p G b ≤ 1.00003*(c*G.K₀*m G b) + 1.00003 * weight G j b * b^2 := by
  obtain ⟨i,hi,hcheap⟩ := cheap h.1 hd hj b
  have hf := single_low h hm hb.1 hb.2 hi
  have hs : (blank G b).Enlarged := (stage_low h hm hb.1 ∅ le_rfl Measure.restrict_le_self).1
  have hg := single_gain hs hf.1 h.1.2.1 hi (h.2.2.2.2.1.2.2.1 i hi).1
  have he := hu _ hf.1
  rw [single_P h hb.1 hi hf.1] at he
  have hr := restore h hc hm hb.1 ha
  have hx := (ha _ hf (i+1) (Or.inr ⟨i,hi,rfl⟩) b ⟨hb.1,le_rfl⟩).2.2.2
  have hk := h.1.2.1.trans_le (Small.J_le h.1)
  have he' : 2*c*b*p G b ≤ 1.00003*(c*m G b) +
      2 * (G.law i).real (Iic b) * (single G b i).A (i+1) b := by
    linarith only [hg,he,hr,h.1.2.2]
  have hw : 0 ≤ weight G j b := mul_nonneg (Small.alpha_le h.1.1 _).1 (frac_nonneg _ _ _)
  simp only [weight,fraction] at hcheap hw ⊢
  linarith only [mul_le_mul_of_nonneg_left he' hk.le,
    mul_le_mul_of_nonneg_left hx (measureReal_nonneg (μ:=G.law i) (s:=Iic b)),
    mul_le_mul_of_nonneg_right hcheap (sq_nonneg b),mul_nonneg hw (sq_nonneg b)]

end Sharp.PS.Floor
