module

public import ProphetSecretary.Proofs.IID.FinitePoissonDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite
open scoped Ranked

/-! Instead of tracking the entire path of past cutoffs, keep only the total
survival mass z of one rival on the elapsed interval of length 1 − s. Its
average on that interval is p = z / (1 − s). Jensen's inequality gives
a lower bound on the chance that all n − 1 rivals have survived. -/

variable {n : ℕ} {s z p b r : ℝ}

def surv (n : ℕ) (s z : ℝ) :=
  exp (((n:ℝ)-1)*(1-s)*log (z/(1-s)))

theorem w_mem (hn : 2 ≤ n) {R : ℝ} (hb : b ∈ Icc 0 R) : w n b ∈ Icc (w n R) 1 := by
  have hn' := denom_pos hn
  exact ⟨exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hb.2) hn'.le),
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.1) hn'.le)⟩

theorem surv_eq (n : ℕ) (hs : s < 1) (p : ℝ) :
    surv n s ((1-s)*p) = exp (((n:ℝ)-1)*(1-s)*log p) := by
  rw [surv, mul_div_cancel_left₀ p (sub_pos.mpr hs).ne']

theorem surv_le (hn : 2 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) (hs' : s < 1) (hp : 0 < p) :
    surv n s ((1-s)*p) ≤ (s+(1-s)*p)^(n-1) := by
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ (log p)) hs.1
    (sub_nonneg.mpr hs.2) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one,exp_log hp] at h
  rw [surv_eq n hs', mul_assoc, show (n:ℝ)-1 = ((n-1 : ℕ):ℝ) by rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one], exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

theorem surv_deriv (n : ℕ) (hs : s < 1) (hp : 0 < p) (r : ℝ) :
    HasDerivAt (fun t => surv n (s-t) ((1-s)*p+t*r))
      (surv n s ((1-s)*p)*(((n:ℝ)-1)*(log p + r/p-1))) 0 := by
  have ha := sub_pos.mpr hs
  have h₁ : HasDerivAt (fun t => 1-(s-t)) 1 (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_sub s).const_sub 1)
  have h₂ : HasDerivAt (fun t => (1-s)*p+t*r) r (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add ((1-s)*p))
  have h₃ := (h₂.div h₁ (by simpa using ha.ne')).log
    (by simpa using (div_pos (mul_pos ha hp) ha).ne')
  have h := ((h₁.const_mul ((n:ℝ)-1)).mul h₃).exp
  simp only [Pi.mul_apply, Pi.div_apply,sub_zero, zero_mul, add_zero, mul_one, mul_div_cancel_left₀ p ha.ne'] at h
  rw [surv_eq n hs]
  convert h using 1
  · rfl
  field_simp [ha.ne']
  ring

/-- Adding a short time segment with survival w(b) incurs logarithmic loss
at most b. This is the tangent inequality for the logarithm. -/
theorem surv_slope (hn : 2 ≤ n) (hp : 0 < p) (b : ℝ) :
    -b ≤ ((n:ℝ)-1)*(log p + w n b/p-1) := by
  have hm := denom_pos hn
  have hr := w_pos n b
  have h := log_le_sub_one_of_pos (div_pos hr hp)
  rw [log_div hr.ne' hp.ne', w, log_exp] at h
  rw [mul_comm, ← div_le_iff₀ hm]
  unfold w
  linarith

end Sharp.IID.FinitePoisson
