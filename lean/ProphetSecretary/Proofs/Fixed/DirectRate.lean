module

public import ProphetSecretary.Proofs.Fixed.DirectRateArea
public import ProphetSecretary.Proofs.Fixed.DirectRatePrice
public import ProphetSecretary.Proofs.Fixed.DirectRateBase
public import ProphetSecretary.Proofs.Fixed.DirectSmooth
public import ProphetSecretary.Proofs.Fixed.DirectMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
open Parameter

variable {l L a z x : ℝ}

private theorem rate_initial (hl : 0 < l) (hu : L ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1) :
    Upper ((1-cplus)*1+1/3) (Icc l L) (fun r => Parameter.base r a) := by
  have hc : Convex ℝ (Icc l L) := convex_Icc _ _
  refine (upper_iff hc).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  have hh := (upper_iff hc).mp (u_upper hl hu ha) p hp q hq hpq α β hα hβ he
  have ht := (upper_iff hc).mp
    (pending_smooth hl hu ha (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩)).curv
    p hp q hq hpq α β hα hβ he
  unfold Parameter.base
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-cplus by unfold cplus; norm_num),
    ht,congrArg (· * cplus) he]

private theorem rate_entry (hl : 0 < l) (hu : L ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ unit) (hx : x ∈ unit) (D : ℝ) :
    Upper 5 (Icc l L) (fun r => Parameter.base r a + r * (value r a (r*z) x - D)) := by
  have h₁ := rate_correction hl hu ha hz hx
    (fun s hs => pending_smooth hl hu ha hs) (fun s hs => spent_smooth hl hu ha hs)
  have h₂ := success_upper hl hu hz hx D
  have hv : Upper (7/3+7/4+0) (Icc l L) (fun r => value r a (r*z) x - D) := by
    simpa only [value,add_sub_assoc] using upper_add h₁.1 h₂.1
  have hh := upper_mul_rate (K:=cplus) (A:=0.65) hv (by norm_num)
    (fun r hr => ⟨hl.le.trans hr.1,hr.2.trans hu⟩) (by
      intro p hp q hq hpq
      unfold value
      linarith only [h₁.2 hp hq hpq,h₂.2 p hp q hq hpq])
  exact upper_mono (upper_add (rate_initial hl hu ha) hh) (by unfold cplus; norm_num)

/-- The rate estimate of fix-num.tex, including both moving endpoints,
the mark infimum and the rank integral. -/
theorem rate (c : Cells) (hl : 0 < l) (hu : L ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1) :
    Upper 5 (Icc l L) (fun r => direct r a c.D) := by
  refine direct_upper c (l:=fun r => r) (a:=fun _ => a) (convex_Icc _ _) ?_
    (fun _ hz _ hx => rate_entry hl hu ha hz hx _)
  intro r hr
  have hh : r ∈ Ioc (0:ℝ) 0.65 := ⟨hl.trans_le hr.1,hr.2.trans hu⟩
  exact ⟨hh.1,ha.1,curve_time hh ha,fun _ => mark hh.1 hh.2 ha.1,curve_rank hh ha⟩

end Sharp.Fixed.DirectCheck
