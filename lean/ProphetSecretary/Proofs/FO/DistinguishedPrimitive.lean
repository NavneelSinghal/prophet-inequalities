module

public import ProphetSecretary.Proofs.FO.DistinguishedMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Polygon Arrival

variable (p : LocalScore)

def nodeP (x : ℝ) := x - ∫ w in (0:ℝ)..x, p.y w
def cut (x : ℝ) := max 0 (min p.a (1-nodeP p x/(p.cost*x)))
def H (u : ℝ) := -log (1-u)
def R (x u : ℝ) :=
  nodeP p x * max 0 (H u - H (cut p x)) - x*p.cost*max 0 (u-cut p x)

lemma cut_mem (x : ℝ) : cut p x ∈ Icc 0 p.a :=
  ⟨le_max_left _ _,max_le p.ha.1.le (min_le_left _ _)⟩

lemma H_mono {u v : ℝ} (h : u ≤ v) (hv : v < 1) : H u ≤ H v :=
  neg_le_neg (Real.log_le_log (sub_pos.mpr hv) (sub_le_sub_left h _))

lemma residual_eq (x t : ℝ) : residual p t x = nodeP p x - p.cost*x*(1-p.a*t) := by
  unfold residual nodeP loss
  ring

lemma before {x t : ℝ} (hx : 0 < x) (h : p.a*t < cut p x) (ht : 0 ≤ t) :
    residual p t x ≤ 0 := by
  have b := (lt_max_iff.mp h).resolve_left (not_lt.mpr (mul_nonneg p.ha.1.le ht))
  have a := (lt_min_iff.mp b).2
  rw [lt_sub_comm,div_lt_iff₀ (mul_pos p.hc.1 hx)] at a
  rw [residual_eq]
  linarith only [a]

lemma after {x t : ℝ} (hx : 0 < x) (h : cut p x < p.a*t) (ht : t ≤ 1) :
    0 ≤ residual p t x := by
  have b := (max_lt_iff.mp h).2
  have a := (min_lt_iff.mp b).resolve_left (not_lt.mpr (mul_le_of_le_one_right p.ha.1.le ht))
  rw [sub_lt_comm,lt_div_iff₀ (mul_pos p.hc.1 hx)] at a
  rw [residual_eq]
  linarith only [a]

def active (x t : ℝ) := kernelP p.a t * max (residual p t x) 0

lemma kernel_cont {t : ℝ} (ht : t ∈ unitI) : ContinuousOn (kernelP p.a) (uIcc 0 t) := by
  rw [uIcc_of_le ht.1]
  exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    (fun _ hw => (den_pos p ⟨hw.1,hw.2.trans ht.2⟩).ne')

lemma active_int (x : ℝ) {t : ℝ} (ht : t ∈ unitI) : IntervalIntegrable (active p x) volume 0 t := by
  have hc : Continuous (fun u => max (residual p u x) 0) := by
    unfold residual loss
    fun_prop
  exact ((kernel_cont p ht).mul hc.continuousOn).intervalIntegrable

lemma no_active {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (h : p.a*t ≤ cut p x) :
    (∫ u in (0:ℝ)..t, active p x u) = 0 := by
  have eq : EqOn (active p x) (fun _ => 0) (uIoo 0 t) := by
    rw [uIoo_of_le ht]
    intro u hu
    have r := before p hx ((mul_lt_mul_of_pos_left hu.2 p.ha.1).trans_le h) hu.1.le
    rw [active,max_eq_right r,mul_zero]
  rw [intervalIntegral.integral_congr_uIoo eq]
  simp

lemma active_value {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ unitI) :
    (∫ u in (0:ℝ)..t, active p x u) = R p x (p.a*t) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [R,nodeP,active,residual]
  have hc := cut_mem p x
  rcases le_total (p.a*t) (cut p x) with h|h
  · rw [no_active p hx ht.1 h,R,max_eq_left (sub_nonpos.mpr
      (H_mono h (hc.2.trans_lt p.ha.2))),max_eq_left (sub_nonpos.mpr h)]
    ring
  let c := cut p x / p.a
  have c0 : 0 ≤ c := div_nonneg hc.1 p.ha.1.le
  have ct : c ≤ t := (div_le_iff₀ p.ha.1).mpr (by rw [mul_comm];exact h)
  have cm : c ∈ unitI := ⟨c0,ct.trans ht.2⟩
  have ca : p.a*c = cut p x := mul_div_cancel₀ _ p.ha.1.ne'
  have sub : uIcc c t ⊆ uIcc (0:ℝ) t := by
    rw [uIcc_of_le ct,uIcc_of_le ht.1]
    exact Icc_subset_Icc c0 le_rfl
  have eq : EqOn (active p x)
      (fun u => nodeP p x * kernelP p.a u - x*p.cost*p.a) (uIoo c t) := by
    rw [uIoo_of_le ct]
    intro u hu
    have r := after p hx (ca.ge.trans_lt (mul_lt_mul_of_pos_left hu.1 p.ha.1))
      (hu.2.le.trans ht.2)
    have k : kernelP p.a u*(1-p.a*u) = p.a :=
      div_mul_cancel₀ _ (den_pos p ⟨c0.trans hu.1.le,hu.2.le.trans ht.2⟩).ne'
    rw [active,max_eq_left r,residual_eq]
    dsimp only
    linear_combination -p.cost*x*k
  have ik := (kernel_cont p ht).intervalIntegrable (μ := volume)
  have kc := (kernel_cont p cm).intervalIntegrable (μ := volume)
  have area := intervalIntegral.integral_add_adjacent_intervals kc (ik.mono_set sub)
  rw [integral_kernel p.ha cm,integral_kernel p.ha ht,ca] at area
  have hm := H_mono h ((mul_le_of_le_one_right p.ha.1.le ht.2).trans_lt p.ha.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals (active_int p x cm)
      ((active_int p x ht).mono_set sub),no_active p hx c0 ca.le,zero_add,
    intervalIntegral.integral_congr_uIoo eq,intervalIntegral.integral_sub
      ((ik.mono_set sub).const_mul _) intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,R,max_eq_right (sub_nonneg.mpr hm),
    max_eq_right (sub_nonneg.mpr h)]
  unfold H
  linear_combination nodeP p x*area + x*p.cost*ca

lemma raw_swap {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ unitI) :
    raw p x t = ∫ u in (0:ℝ)..t, ∫ w in (0:ℝ)..x, marginal p w u := by
  let φ (w u : ℝ) := marginal p (max 0 w) u
  have m : Measurable (Function.uncurry φ) := by
    have a : Measurable (fun z : ℝ × ℝ => p.cost*(1-p.a*z.2)) :=
      measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_snd))
    exact (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_snd))).mul
      (measurable_const.add ((measurable_const.mul
        ((measurable_const.sub ((y_meas p).comp measurable_fst)).sub a)).mul
        (Measurable.ite (measurableSet_lt a ((rho_meas p).comp measurable_fst))
          measurable_const measurable_const)))
  have hi : Integrable (Function.uncurry φ) ((volume.restrict (Ioc 0 x)).prod
      (volume.restrict (Ioc 0 t))) := by
    apply (integrable_const (lip p)).mono' m.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    exact marginal_bdd p (le_max_left _ _) ⟨hz.1.le,hz.2.trans ht.2⟩
  rw [raw,intervalIntegral.integral_of_le hx,intervalIntegral.integral_of_le ht.1]
  apply Eq.trans _ ((integral_integral_swap hi).trans _)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro w hw
    change (∫ u in (0:ℝ)..t, marginal p w u) = ∫ u in Ioc (0:ℝ) t, φ w u
    simp only [intervalIntegral.integral_of_le ht.1,φ,max_eq_right hw.1.le]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro u _
    dsimp only
    rw [intervalIntegral.integral_of_le hx]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro w hw
    simp only [φ,max_eq_right hw.1.le]

lemma raw_formula {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ unitI) :
    raw p x t = x * H (p.a*t) + p.B*R p x (p.a*t) := by
  have eq : EqOn (fun u => ∫ w in (0:ℝ)..x, marginal p w u)
      (fun u => x*kernelP p.a u + p.B*active p x u) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro u hu
    dsimp only
    rw [marginal_int p hx ⟨hu.1,hu.2.trans ht.2⟩,active]
    ring
  rw [raw_swap p hx ht,intervalIntegral.integral_congr eq,
    intervalIntegral.integral_add ((kernel_cont p ht).intervalIntegrable.const_mul _)
      ((active_int p x ht).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_kernel p.ha ht,active_value p hx ht]
  rfl

/-- Integrated block score (blockprimitive), used for the grid blocks
and for each of the two partial-cell corrections. -/
theorem block_formula (g : Polygon) (p : LocalScore) {i j : ℕ} (hj : j ≤ g.m)
    (h : i ≤ j) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    g.block p i j t = (g.x j - g.x i)*H (p.a*t)+p.B*(R p (g.x j) (p.a*t) - R p (g.x i) (p.a*t)) := by
  rw [← g.raw_block p hj h ht,raw_formula p (g.nod_nonneg hj) ht,
    raw_formula p (g.nod_nonneg (h.trans hj)) ht]
  ring

end Sharp.FO.Big
