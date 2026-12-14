module

public import ProphetSecretary.Proofs.Games.MassReduction
public import ProphetSecretary.Proofs.Prices.Rounding
import Mathlib.Tactic.Linarith

/-! Lower bounds on the deterministic offer obtained by iterating the
trial inequality with outward rounding. -/

@[expose] public section
noncomputable section
namespace Sharp.PS.Mass
open Sharp.Prices.Cert

def improve (x L u : ℕ) : ℕ → ℕ
  | 0 => dn c₀ x
  | n+1 =>
    let D := improve x L u n
    let δ := min (min D (S/2)) (lo (dn L u) (2*S+L))
    max D (min S (dn c₀ x + dn D δ - up (max D (S/2)) (m2 δ)))

theorem improve_le {q d a : ℝ} {x L u : ℕ} (h : Improved q d a)
    (hq : val x ≤ q) (hl : val L ≤ -Real.log q) (ha : val u ≤ a)
    (hd : 0.72*q ≤ d) (n : ℕ) : val (improve x L u n) ≤ d := by
  have hc := dn_of val_c₀.le hq
  induction n with
  | zero => exact hc.trans hd
  | succ n ih =>
    let D := improve x L u n
    let δ := min (min D (S/2)) (lo (dn L u) (2*S+L))
    change val (max D (min S (dn c₀ x + dn D δ - up (max D (S/2)) (m2 δ)))) ≤ d
    rw [val_max,val_min,val_one]
    refine max_le ih ?_
    rcases le_total 1 d with h1|h1
    · exact (min_le_left _ _).trans h1
    change val D ≤ d at ih
    have hδ : val δ ≤ min d (1/2) := by
      rw [show val δ = _ from val_min _ _,val_min,val_half]
      exact (min_le_left _ _).trans (min_le_min ih le_rfl)
    have hδ' : val δ ≤ -Real.log q * a / (2 + -Real.log q) := by
      have hL := nn L
      have hq' := hL.trans hl
      refine (val_le.mpr (min_le_right _ _)).trans ?_
      refine (lo_of (dn_of (le_refl (val L)) ha) (y:=2+val L)
        (by rw [val_add,twice,val_one,mul_one]) (by linarith)).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith only [mul_le_mul_of_nonneg_right hl ((nn u).trans ha)]
    have hb := h h1 _ ⟨nn δ,hδ⟩ hδ'
    -- Lowering d to D loses at most (d-D)δ² in the subtracted term.
    have hm : max d (1/2) - max (val D) (1/2) ≤ d - val D := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith only [le_max_left (val D) (1/2:ℝ)])
        (by linarith only [ih,le_max_right (val D) (1/2:ℝ)])
    have hs : val δ ^ 2 ≤ val δ := by
      rw [sq]
      exact mul_le_of_le_one_left (nn δ) (by linarith only [hδ.trans (min_le_right _ _)])
    have hm' := mul_le_mul hm hs (sq_nonneg _) (sub_nonneg.mpr ih)
    refine (min_le_right _ _).trans ?_
    rw [val_sub_pos]
    refine max_le ?_ ((nn D).trans ih)
    have h₁ := add_dn hc (dn_le D δ)
    have h₂ := up_of (val_max D (S/2)).ge (le_m2 δ) (sq_nonneg _)
    rw [val_half] at h₂
    exact (sub_le_sub h₁ h₂).trans (by linarith only [hb,hm'])

end Sharp.PS.Mass
