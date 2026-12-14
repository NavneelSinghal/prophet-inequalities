module

public import ProphetSecretary.Proofs.Games.MassEstimates
public import ProphetSecretary.Proofs.Games.TrialCutoff
public import ProphetSecretary.Proofs.Games.MomentWait
public import ProphetSecretary.Proofs.Prices.AreaLip
import all ProphetSecretary.Proofs.Prices.OrdinaryK
import Mathlib.Tactic.Linarith

/-! Reduction of the mass assertion to the scalar exclusion in cap.tex. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game Prices Prices.Area
variable {E : Normal}

def cap (q : ℝ) := 0.723*(2-q)/(2*0.277)

def Improved (q d a : ℝ) : Prop :=
  d ≤ 1 → ∀ δ ∈ Icc 0 (min d (1/2)), δ ≤ -log q * a / (2 + -log q) →
    0.72*q + d*δ - max d (1/2)*δ^2 ≤ d

def Exclusion : Prop :=
  ∀ q r a d p g α R : ℝ, q ∈ Icc 0.25 0.52205 → r ∈ Icc q 1 →
    d ∈ Ico (0.72*q) a → a ≤ cap q → p ∈ Icc 0 (0.45*q) → g ∈ Icc 0.72 0.723 →
    α ∈ Icc 0 1 → R ∈ Icc 0 (g*p*r) →
    1-g + (r-q)*R ≤ α → g*p*r - 2*p^2*(a-d)^2 ≤ R →
    α * B a (cap q) r ≤ R → α * I a (cap q) r ≤ (a-d)*g*p*r →
    Improved q d a → False

theorem a_le_V (h : E.valid) : E.a ≤ E.G.V :=
  (mul_le_mul_iff_right₀ (sub_pos.mpr (q_range h).2)).mp
    ((Mo_bounds h).1.trans (Mo_bounds h).2)

theorem improved (h : E.valid) (hc : 0.72 ≤ c) : Improved E.q E.d E.a := by
  intro hd δ hδ hu
  have hl : 0 < E.rate := neg_pos.mpr (log_neg (q_range h).1 (q_range h).2)
  change δ ≤ E.rate * E.a / (2 + E.rate) at hu
  rw [le_div_iff₀ (by positivity)] at hu
  have hk : E.rate * E.a ≤ E.KO := by
    rw [Ordinary.K_split h (a_le_V h)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (a_le_V h)
      (fun x hx => (Ordinary.ell_mem h (((d_pos h).trans (d_lt h)).le.trans hx.1)).1))
  have hk' : δ + E.rate*(E.d+δ)/2 ≤ E.KO := by
    linarith only [hk,hu,mul_le_mul_of_nonneg_left (d_lt h).le hl.le]
  have hw := cutoff_verified E h hd δ hδ hk'
  linarith only [hw.1,hw.2,mul_le_mul_of_nonneg_right hc (q_range h).1.le]

theorem V_cap (h : E.valid) : E.G.V ≤ cap E.q := by
  have hc := first_bound.2.1.trans_lt first_bound.2.2
  have hn : 0 ≤ 1+E.G.V-E.q/2 := by linarith only [(bound h).1,(q_range h).2]
  unfold cap
  rw [le_div_iff₀ (by norm_num)]
  linarith only [Moment.wait_bound h c_pos.le,mul_le_mul_of_nonneg_right hc.le hn]

theorem of_exclusion (h : E.valid) (hq : E.q ∈ Icc 0.25 0.52205)
    (hc : 0.72 ≤ c) (hex : Exclusion) : 0.45*E.q ≤ E.p := by
  by_contra! hlt
  obtain ⟨r,α,R,t⟩ := estimates h (V_cap h)
  have hd := (mul_le_mul_of_nonneg_right hc (q_range h).1.le).trans
    ((R_d h).symm.le.trans (R_le h (d_pos h).le))
  exact hex E.q r E.a E.d E.p c α R hq t.q_mem ⟨hd,d_lt h⟩
    ((a_le_V h).trans (V_cap h)) ⟨measureReal_nonneg,hlt.le⟩
    ⟨hc,first_bound.2.1.trans first_bound.2.2.le⟩ t.α_mem t.r_mem t.expiry t.before
    t.eligibility t.gain (improved h hc)

end Sharp.PS.Mass
