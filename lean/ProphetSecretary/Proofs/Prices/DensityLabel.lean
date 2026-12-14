module

public import ProphetSecretary.Proofs.Prices.DensityDenominator
public import ProphetSecretary.Proofs.Prices.DensityMomentOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Displacement left over after deducting the time term, for a single
label. The two bounds for low levels use the first and second moments of
the positive tail above a, respectively. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Prices.Density

variable {p k l v N a V x s δ : ℝ}

def denom (l : ℝ) := exp (-l/2)*(1+l^2/32)
theorem denom_pos (l : ℝ) : 0 < denom l := by unfold denom; positivity

theorem odds_eq (hp : p < 1) (hk : k = -log (1-p)) :
    p/(1-p) = exp k - 1 := by
  rw [hk,exp_neg,exp_log (sub_pos.mpr hp)]
  have := sub_pos.mpr hp
  field_simp
  ring

private theorem odds_lower (hp : p < 1) (hk : k = -log (1-p)) (hk₀ : 0 ≤ k) :
    k+k^2/2 ≤ p/(1-p) := by
  have he := Real.sum_le_exp_of_nonneg hk₀ 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [odds_eq hp hk]
  linarith only [he]

private theorem square_bound (hV : a ≤ V) (hvN : v ≤ N)
    (hsq : v^2 ≤ 2*(V-a)*(N-v)) (k : ℝ) :
    v+k*v/2 ≤ N+k^2/2*((V-a)/4) := by
  rcases hV.eq_or_lt with he|he
  · rw [he,sub_self] at hsq ⊢
    have hv : v = 0 := by nlinarith
    rw [hv] at hvN ⊢
    linarith only [hvN]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  nlinarith only [hsq,sq_nonneg (v-k*(V-a)/2)]

theorem residual_low (hp : p ∈ Ico 0 1) (hk : k = -log (1-p)) (hk₀ : 0 ≤ k)
    (ha : 0 ≤ a) (hV : a ≤ V) (hx : x ≤ a) (hs : 0 ≤ s)
    (hv : 0 ≤ v) (hvN : v ≤ N) (hsq : v^2 ≤ 2*(V-a)*(N-v))
    (hδ : δ ≤ (v+p*(a-x/2))/(1-p/2)) :
    pos (δ-p/(1-p)*s) ≤ k*pos (a-x/2-s)+N +
      min (k*N/2) (k^2/2 * pos ((V-a)/4-s)) := by
  have hN := hv.trans hvN
  have hd : 0 < 1-p/2 := by linarith [hp.2]
  have hfrac : p/(1-p/2) ≤ k := hk ▸ neglog_frac hp
  have hinv : 1/(1-p/2) ≤ 1+k/2 := by
    have he : 1/(1-p/2) = 1+p/(1-p/2)/2 := by
      have he : 0 < 2-p := by linarith
      field_simp
      ring
    rw [he]
    linarith only [hfrac]
  have hu : δ ≤ k*(a-x/2)+(1+k/2)*v := by
    refine hδ.trans ?_
    rw [show (v+p*(a-x/2))/(1-p/2) = p/(1-p/2)*(a-x/2)+1/(1-p/2)*v by ring]
    exact add_le_add (mul_le_mul_of_nonneg_right hfrac (by linarith only [hx,ha]))
      (mul_le_mul_of_nonneg_right hinv hv)
  have he : δ-p/(1-p)*s ≤ k*pos (a-x/2-s) + (v+k*v/2-k^2/2*s) := by
    have hz : a-x/2-s ≤ pos (a-x/2-s) := le_max_left _ _
    linarith only [hu,mul_le_mul_of_nonneg_left hz hk₀,
      mul_le_mul_of_nonneg_right (odds_lower hp.2 hk hk₀) hs]
  apply max_le
  · rw [add_assoc]
    refine he.trans (add_le_add le_rfl ?_)
    rw [add_min]
    apply le_min
    · linarith only [hvN,mul_le_mul_of_nonneg_left hvN hk₀,mul_nonneg (sq_nonneg k) hs]
    · have hz : (V-a)/4-s ≤ pos ((V-a)/4-s) := le_max_left _ _
      linarith only [square_bound hV hvN hsq k,mul_le_mul_of_nonneg_left hz (sq_nonneg k)]
  · unfold pos
    positivity

theorem residual_high (hp : p ∈ Ico 0 1) (hk : k = -log (1-p)) (hk₀ : 0 ≤ k)
    (hkl : k ≤ l) (ha : 0 ≤ a) (hs : 0 ≤ s) (hv : 0 ≤ v) (hvN : v ≤ N)
    (hδ : δ ≤ (v+p*(a/2))/((1-p/2)*T₀ (l-k))) :
    pos (δ-p/(1-p)*s) ≤ (k*pos (a/2-denom l*s)+N)/denom l := by
  have hh := denom_pos l
  have hN := hv.trans hvN
  have hk' : p ≤ k := by rw [hk]; linarith only [neglog_ge hp,sq_nonneg p]
  have hu : δ ≤ (N+k*(a/2))/denom l := hδ.trans
    (div_le_div₀ (by positivity) (add_le_add hvN (mul_le_mul_of_nonneg_right hk' (div_nonneg ha zero_le_two)))
      hh (denominator hp.2 hk hk₀ hkl))
  have ho : k ≤ p/(1-p) := by linarith only [odds_lower hp.2 hk hk₀,sq_nonneg k]
  apply max_le
  · rw [le_div_iff₀ hh] at hu ⊢
    have hz : a/2-denom l*s ≤ pos (a/2-denom l*s) := le_max_left _ _
    linarith only [hu,mul_le_mul_of_nonneg_left hz hk₀,
      mul_le_mul_of_nonneg_right ho (mul_nonneg hh.le hs)]
  · unfold pos
    positivity

end Sharp.Prices.Density
