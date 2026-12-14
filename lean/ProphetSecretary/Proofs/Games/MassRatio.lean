module

public import ProphetSecretary.Proofs.Games.MassReduction
public import ProphetSecretary.Proofs.Prices.Rounding
import Mathlib.Tactic.Linarith

/-! The two necessary inequalities for a box at the end of cap-num.tex. -/
@[expose] public section
noncomputable section
open Set Sharp.Prices.Cert
namespace Sharp.PS.Mass

def factor (X T E Y : ℕ) :=
  max (27700000 + dn X (T-E)) (lo 27700000 (S - dn X Y))

/-- Cross-multiplying the bound on the expiry ratio also covers A = 0.
Increasing A to the upper endpoint increases the additive term by at most
the width of the interval. This suffices since A ≤ 0.18 < 0.277 ≤ α. -/
theorem ratio_le {A e B I R α ξ G : ℝ} {X T E Y J : ℕ}
    (hA : A ∈ Icc 0 (val T)) (hT : val T ≤ 0.18) (he : e ≤ val E)
    (hξ : ξ ∈ Icc (val X) 1) (hα : 0 ≤ α) (hR : R ∈ Icc 0 A)
    (hf : 0.277 + ξ*R ≤ α) (hbefore : A-e ≤ R) (hB : B ∈ Icc (val Y) (1/2))
    (hI : val J ≤ I) (h₁ : α*B ≤ R) (h₂ : α*I ≤ G*A) (hG : 0 ≤ G) :
    val (factor X T E Y)*val Y ≤ val T ∧ val (factor X T E Y)*val J ≤ G*val T := by
  have hc : val 27700000 = 0.277 := by norm_num [val,S]
  have hx := (nn X).trans hξ.1
  have ha : 0.277 ≤ α := (le_add_of_nonneg_right (mul_nonneg hx hR.1)).trans hf
  have hp : 0 < α := lt_of_lt_of_le (by norm_num) ha
  have hw := sub_nonneg.mpr hA.2
  have hfac : val (factor X T E Y) ≤ α + (val T - A) := by
    rw [factor,val_max]
    apply max_le
    · have hsub : val (T-E) ≤ R + (val T - A) := by
        rw [val_sub_pos]
        exact max_le (by linarith only [he,hbefore]) (add_nonneg hR.1 hw)
      refine (add_dn hc.le (dn_of hξ.1 hsub)).trans ?_
      linarith only [hf,mul_le_of_le_one_left hw hξ.2]
    · have hb := (nn Y).trans hB.1
      have hd : 0 < 1-ξ*B := by
        linarith only [mul_le_of_le_one_left hb hξ.2,hB.2]
      refine (lo_of hc.le (sub_up val_one.ge (dn_of hξ.1 hB.1)) hd).trans
        (le_trans ?_ (le_add_of_nonneg_right hw))
      rw [div_le_iff₀ hd]
      linarith only [hf,mul_le_mul_of_nonneg_left h₁ hx]
  have hratio : val (factor X T E Y)*A ≤ α*val T := by
    have hle : A ≤ α := by linarith only [hA.2,hT,ha]
    linarith only [mul_le_mul_of_nonneg_right hfac hA.1,mul_le_mul_of_nonneg_left hle hw]
  constructor
  · have hy := ((mul_le_mul_of_nonneg_left hB.1 hα).trans h₁).trans hR.2
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hratio,mul_le_mul_of_nonneg_left hy (nn (factor X T E Y))]
  have hj := (mul_le_mul_of_nonneg_left hI hα).trans h₂
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [mul_le_mul_of_nonneg_left hratio hG,
    mul_le_mul_of_nonneg_left hj (nn (factor X T E Y))]

end Sharp.PS.Mass
