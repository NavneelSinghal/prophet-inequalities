module

public import ProphetSecretary.Proofs.Games.WindowCaps
public import ProphetSecretary.Proofs.Games.WindowPolicy
public import ProphetSecretary.Proofs.Games.WindowOnline
public import ProphetSecretary.Proofs.Windows.Limits
public import ProphetSecretary.Proofs.Windows.Time

/-! Applying the window bound, win.tex:1149–1202. For all sufficiently
large approximations, the percentile bound implies the two caps, so the
certificate bounds the duration and the policy achieves the target.
The prophet value is unchanged and the online bound passes to the limit. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Prices Windows

variable {E : Normal}

theorem guarantee (h : E.valid) (hr : RankBound E) (hw : FiniteWindows)
    {g β : ℝ} (ht : target g E.q β) (hβ : β*E.q ≤ E.p) : g * E.G.P ≤ E.G.V := by
  have hg : g ∈ Ioo (0:ℝ) 1 := by
    rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  apply online h
  filter_upwards [eventually_ge_atTop 1,eventually_admissible h] with n hn hl
  obtain ⟨m,X,D,a,hR,hL⟩ := exists_list h hn hl
  have hm : 0 < m := D.pos
  obtain ⟨d,hd⟩ := Length.solve hm hL.offers hg
  let A : Windows.System m := ⟨X,g,d⟩
  have ha : A.base := ⟨hm,hL.offers,hg,hd⟩
  have hh := hypotheses (A := A) h hL hr ha hβ
  rw [← prophet h hn]
  exact policy A (full_bound h hn) hR h.2.1 h.1.1.2.1 ha (time A hh ht hw)

theorem guarantees (hr : ∀ E : Normal, E.valid → RankBound E) (hw : FiniteWindows) :
    0.72 ≤ c ∧
    ∀ E : Normal, E.valid → E.q ∈ Ioc 0 0.52205 → (0.25 ≤ E.q → 0.45*E.q ≤ E.p) →
      0.72263539 * E.G.P ≤ E.G.V := by
  constructor
  · obtain ⟨E,h⟩ := normalized.1
    have hp : 0 < E.G.P := by
      rw [P]
      exact add_pos_of_pos_of_nonneg h.1.2.1 (integral_nonneg E.G.M_nonneg)
    refine le_of_mul_le_mul_right ?_ hp
    rw [← h.1.2.2]
    exact guarantee h (hr E h) hw (.inl ⟨rfl,Area.q_range h,rfl⟩)
      (by rw [zero_mul]; exact measureReal_nonneg)
  · intro E h hq hp
    refine guarantee h (hr E h) hw (.inr ⟨rfl,hq,rfl⟩) ?_
    split
    · rw [zero_mul]; exact measureReal_nonneg
    · exact hp (le_of_not_gt ‹¬ E.q < 0.25›)

end Sharp.PS.Window
