module

public import ProphetSecretary.Proofs.FO.DistinguishedDual

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Polygon

variable {n : ℕ} {a : Fin n → ℝ}

/-- The series for Ψ is the difference of two shifted logarithm series.
The quadratic term is kept exactly, the others bounded geometrically. -/
lemma psi_bound {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    psi u ≤ u^2/2 + u^3/(6*(1-u)) := by
  have ha : |u| < 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
  have log := Real.hasSum_pow_div_log_of_abs_lt_one ha
  have ser : HasSum (fun n : ℕ => u^(n+2)/(((n:ℝ)+1)*(n+2))) (psi u) := by
    have h := (log.mul_left u).sub ((hasSum_nat_add_iff' 1).mpr log)
    convert h.congr_fun (g := fun n : ℕ => u^(n+2)/(((n:ℝ)+1)*(n+2))) (by
      intro i
      push_cast
      rw [show i+2 = i+1+1 by omega, pow_succ]
      field_simp
      ring) using 1
    simp [psi]
    ring
  have h := (hasSum_nat_add_iff' 1).mpr ser
  have hg := (hasSum_geometric_of_lt_one hu.1 hu.2).mul_left (u^3/6)
  have bd := hasSum_le (hf := h) (hg := hg) (by
    intro i
    push_cast
    rw [show i+1+2 = i+3 by omega,pow_add,show u^3/6*u^i = u^i*u^3/6 by ring]
    have hn := hu.1
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith only [Nat.cast_nonneg (α := ℝ) i,sq_nonneg (i:ℝ)])
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_add,one_mul] at bd
  rw [show u^3/(6*(1-u)) = u^3/6*(1-u)⁻¹ by rw [div_eq_mul_inv, mul_inv,div_eq_mul_inv]; ring]
  linarith only [bd]

lemma intercept_bound {a y : ℝ} (ha : 0 ≤ a) (hy : y ∈ unitI) :
    intercept (2*a) y ≤ 2*y^2*(a^2 - 2*(1-y/3)*(a^3/(1+2*a))) := by
  let u := theta (2*a)*y
  have hn : 0 ≤ 2*a := by positivity
  have hp := theta_mem hn hy
  have h : 0 < 1 + 2*a := by positivity
  have b : 1/(1+2*a) ≤ 1-u := by
    apply le_trans _ (sub_le_sub_left (mul_le_of_le_one_right
      (show 0 ≤ theta (2*a) from div_nonneg hn h.le) hy.2) 1)
    unfold theta
    apply le_of_eq
    field_simp
    ring
  have pos : 0 ≤ u := hp.1
  have z : psi u ≤ u^2/2 + u^3/(6*(1/(1+2*a))) :=
    (psi_bound hp).trans (add_le_add_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left b (by norm_num))) _)
  apply (mul_le_mul_of_nonneg_left z h.le).trans
  unfold u theta
  apply le_of_eq
  field_simp
  ring

def other (a : Fin n → ℝ) (k : Fin n) := ∑ i ∈ Finset.univ.erase k, (a i)^2
lemma other_nonneg (a : Fin n → ℝ) (k : Fin n) : 0 ≤ other a k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma sum_other (ha : Speeds a) (k : Fin n) :
    (∑ i ∈ Finset.univ.erase k, a i) = 1-a k := by
  linarith only [Finset.add_sum_erase Finset.univ a (Finset.mem_univ k),ha.2]

/-- Cauchy–Schwarz for the remaining speeds, obtained by expanding the
square with the minimizing coefficient v/(1−d+2v). -/
lemma other_cauchy (ha : Speeds a) (k : Fin n) (hd : a k < 1) :
    (other a k)^2/(1-a k + 2*other a k) ≤
      ∑ i ∈ Finset.univ.erase k, (a i)^3/(1+2*a i) := by
  let z := other a k / (1-a k + 2*other a k)
  have key (i : Fin n) :
      2*z*(a i)^2-z^2*(a i+2*(a i)^2) ≤ (a i)^3/(1+2*a i) := by
    have hi := ha.1 i
    apply (le_div_iff₀ (by positivity : 0 < 1+2*a i)).mpr
    nlinarith only [mul_nonneg hi.le (sq_nonneg (a i-z*(1+2*a i)))]
  have sum := Finset.sum_le_sum (s := Finset.univ.erase k) (fun i _ => key i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,sum_other ha k] at sum
  apply le_trans _ sum
  have nn := other_nonneg a k
  have pos : 0 < 1-a k+2*other a k := by linarith
  apply le_of_eq
  unfold z
  change _ = 2*_ * other a k - _*(1-a k + 2*other a k)
  field_simp
  ring

def momentFn (d v y : ℝ) := y^2 * (1-d+2*v*y/3)/(1-d+2*v)

lemma ratio_mono {d₀ d v₀ v : ℝ} (hd : d₀ ≤ d) (hd' : d < 1)
    (hv₀ : 0 ≤ v₀) (hv : v₀ ≤ v) :
    v₀/(1-d₀+2*v₀) ≤ v/(1-d+2*v) := by
  rw [div_le_div_iff₀ (by linarith : 0 < 1-d₀+2*v₀) (by linarith : 0 < 1-d+2*v)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hd'.le),
    mul_nonneg (hv₀.trans hv) (sub_nonneg.mpr hd)]

lemma small_intercepts (ha : Speeds a) (k : Fin n) {d v : ℝ} (hd : d ≤ a k)
    (hd' : a k < 1) (hv : 0 ≤ v) (hv' : v ≤ other a k) {y : ℝ} (hy : y ∈ unitI) :
    (∑ i ∈ Finset.univ.erase k, intercept (2*a i) y) ≤ 2*other a k*momentFn d v y := by
  have sum := Finset.sum_le_sum (s := Finset.univ.erase k) (fun i _ =>
    intercept_bound (ha.1 i).le hy)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum] at sum
  have b := (mul_le_mul_of_nonneg_left (ratio_mono hd hd' hv hv') (other_nonneg a k))
  rw [← mul_div_assoc,← mul_div_assoc, ← sq] at b
  have c := b.trans (other_cauchy ha k hd')
  apply sum.trans
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left c (by linarith only [hy.2] : 0 ≤ 2*(1-y/3))) _)
    (by positivity : 0 ≤ 2*y^2))
  apply le_of_eq
  have pos : 0 < 1-d+2*v := by linarith
  unfold other momentFn
  field_simp
  ring

variable (p : LocalScore)

lemma moment_integrable (hc : compactY p) (d v : ℝ) :
    IntegrableOn (fun x => momentFn d v (p.y x)) (Ioi 0) := by
  apply y_integrable p hc
  · unfold momentFn; fun_prop
  · unfold momentFn
    exact (by fun_prop : Continuous (fun y : ℝ => y^2*(1-d+2*v*y/3)/(1-d+2*v))).continuousOn
  · simp [momentFn]

def tau (d v : ℝ) := 2*(1-p.cost*p.a-(∫ x in Ioi (0:ℝ), momentFn d v (p.y x)))

lemma small_integrals (hc : compactY p) (ha : Speeds a) (k : Fin n)
    {d v : ℝ} (hd : d ≤ a k) (hd' : a k < 1) (hv : 0 ≤ v) (hv' : v ≤ other a k) :
    (∑ i ∈ Finset.univ.erase k, interceptInt p (2*a i)) ≤
      2*other a k*(∫ x in Ioi (0:ℝ), momentFn d v (p.y x)) := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ.erase k) :=
    intercept_int p hc (show 0 ≤ 2*a i from mul_nonneg (by norm_num) (ha.1 i).le)
  unfold interceptInt
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ hi)
    ((moment_integrable p hc d v).integrable.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact small_intercepts ha k hd hd' hv hv' (p.hy (mem_Ioi.mp hx).le)

end Sharp.FO.Big
