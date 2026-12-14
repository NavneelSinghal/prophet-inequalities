module

public import ProphetSecretary.Proofs.IID.MiddleDensity
public import ProphetSecretary.Proofs.IID.MiddleBounds
public import ProphetSecretary.Proofs.IID.RankValue
import Mathlib.Tactic.Linarith

/-! Reduction of the performance and localization statements in
iid/lower-bound.tex to the middle admission schedules, scalar enclosures
and the common-cutoff performance outside the middle interval. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Middle
open Admission Ranked

/-- Identities for the two admission times at one rate. They only involve
real functions of time and rank, independent of the ranked prize amounts. -/
def Implements (l H : ℝ) : Prop :=
  ∃ (r : Admission.Rule) (θ S : ℝ → ℝ), r.Valid l ∧ r.Times l θ S ∧
    r.anchor = lower * exp (-l) ∧
    (∀ v ∈ Icc 0 l, r.density θ S 0 - r.density θ S v = lower * (1-exp (-v))) ∧
    H = l * (1-lower-r.rejected 1)

variable {H : ℝ → ℝ}

theorem ratio (h : Bounds H) {I : Ranked} (hi : I.rate ∈ Icc 0.30 0.55)
    (hs : Implements I.rate (H I.rate)) :
    lower ≤ I.ratio ∧ (1/10^13 ≤ |I.rate-anchorRate| → upper < I.ratio) := by
  obtain ⟨r,θ,S,hr,ht,hb,hm,he⟩ := hs
  have hv := Rule.legal hr
  have hp := Ranked.mass_formula hv (r.density θ S) (Rule.density_eq hr ht)
    ((Rule.beta hr).trans hb) hm
  obtain ⟨hh,hg⟩ := h.surplus hi
  rw [← Rule.miss hr] at he
  have hq := Ranked.ratio_of_surplus (by linarith only [hi.2] : I.rate ≤ 1) hp.1 he
    hh.le (Ranked.earn_le hv)
  refine ⟨(le_add_of_nonneg_right (div_nonneg hh.le I.hr.le)).trans hq, fun hz => ?_⟩
  apply lt_of_lt_of_le _ hq
  rw [add_comm, ← sub_lt_iff_lt_add, lt_div_iff₀ I.hr]
  exact hg hz

variable (h : Bounds H) (hs : ∀ l ∈ Icc (0.30:ℝ) 0.55, Implements l (H l))
    (hout : ∀ I : Ranked, I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate → 0.722635390 ≤ I.ratio)
include h hs hout

theorem all_rates (I : Ranked) : lower ≤ I.ratio ∧
    (I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate → 0.722635390 ≤ I.ratio) := by
  refine ⟨?_, hout I⟩
  by_cases ho : I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate
  · exact le_trans (by norm_num [lower]) (hout I ho)
  push Not at ho
  have hi := Ioo_subset_Icc_self (show I.rate ∈ Ioo 0.30 0.55 from ho)
  exact (ratio h hi (hs _ hi)).1

theorem gap (I : Ranked) (hi : ¬ |I.rate-anchorRate| < 1/10^13) : upper < I.ratio := by
  by_cases ho : I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate
  · exact lt_of_lt_of_le (by norm_num [upper]) (hout I ho)
  push Not at ho
  have hm := Ioo_subset_Icc_self (show I.rate ∈ Ioo 0.30 0.55 from ho)
  exact (ratio h hm (hs _ hm)).2 (le_of_not_gt hi)

theorem localize (hCP : CP = infRates univ) (hu : CP < upper) :
    infRates univ = infRates {l | |l-anchorRate| < 1/10^13} ∧
    infRates univ = infRates (Iic 0.410) :=
  localize_of_gap hCP hu fun I hi => (gap h hs hout I hi).le

end Sharp.IID.Middle
