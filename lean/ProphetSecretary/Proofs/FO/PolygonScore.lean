module

public import ProphetSecretary.FreeOrder

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon

abbrev unitI : Set ℝ := Icc 0 1

/-- The average of an increasing function lies between its endpoint values.
This gives convexity of the primitive, even at jumps of the marginal score. -/
lemma convex_primitive {L : ℝ} (f : ℝ → ℝ) (hf : MonotoneOn f (Icc 0 L)) :
    ConvexOn ℝ (Icc 0 L) (fun t => ∫ u in (0:ℝ)..t, f u) := by
  have int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      IntervalIntegrable f volume a b :=
    (hf.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  apply convexOn_of_slope_mono_adjacent (convex_Icc 0 L)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc 0 L := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
  have i₁ := int hx.1 hxy.le hy.2
  have i₂ := int hy.1 hyz.le hz.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (int le_rfl hy.1 hy.2) i₂,
    add_sub_cancel_left,
    ← intervalIntegral.integral_add_adjacent_intervals (int le_rfl hx.1 hx.2) i₁,
    add_sub_cancel_left]
  apply le_trans (b := f y)
  · apply (div_le_iff₀ (sub_pos.mpr hxy)).mpr
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hxy.le i₁ intervalIntegrable_const
      fun u hu => hf ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hy hu.2
  · apply (le_div_iff₀ (sub_pos.mpr hyz)).mpr
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const i₂
      fun u hu => hf hy ⟨hy.1.trans hu.1, hu.2.trans hz.2⟩ hu.1

variable (p : LocalScore)

def rho (x : ℝ) := if x = 0 then 1-p.y 0 else 1-(∫ w in (0:ℝ)..x, p.y w)/x

def marginal (x u : ℝ) := kernelP p.a u * (1+p.B*(1-p.y x-p.cost*(1-p.a*u)) *
    ind (rho p x > p.cost*(1-p.a*u)))

lemma int_y {x z : ℝ} (hx : 0 ≤ x) (h : x ≤ z) : IntervalIntegrable p.y volume x z :=
  (p.anti.mono (by rw [uIcc_of_le h]; exact fun u hu => hx.trans hu.1)).intervalIntegrable

lemma rho_le {x : ℝ} (hx : 0 ≤ x) : rho p x ≤ 1 - p.y x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, rho]
  simp only [rho, ite_eq_right h.ne', sub_le_sub_iff_left]
  apply (le_div_iff₀ h).mpr
  have c := intervalIntegral.integral_mono_on h.le (intervalIntegrable_const (c := p.y x))
    (int_y p le_rfl h.le) fun u hu => p.anti hu.1 hx hu.2
  simpa [mul_comm] using c

lemma rho_mono : MonotoneOn (rho p) (Ici 0) := by
  intro x hx z hz h
  change 0 ≤ x at hx
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have hz' := hx.trans_lt h
  rcases hx.eq_or_lt with rfl|hx
  · simp only [rho, ite_true, ite_eq_right h.ne', sub_le_sub_iff_left]
    apply (div_le_iff₀ h).mpr
    have c := intervalIntegral.integral_mono_on h.le (int_y p le_rfl h.le)
      (intervalIntegrable_const (c := p.y 0))
      fun u hu => p.anti (mem_Ici.mpr le_rfl) hu.1 hu.1
    simpa [mul_comm] using c
  have c := rho_le p hx.le
  simp only [rho, ite_eq_right hx.ne', ite_eq_right hz'.ne', sub_le_sub_iff_left] at c ⊢
  apply (div_le_iff₀ hz').mpr
  rw [← intervalIntegral.integral_add_adjacent_intervals (int_y p le_rfl hx.le) (int_y p hx.le h.le)]
  have b := intervalIntegral.integral_mono_on h.le (int_y p hx.le h.le)
    (intervalIntegrable_const (c := (∫ w in (0:ℝ)..x, p.y w)/x))
    fun u hu => (p.anti (mem_Ici.mpr hx.le) (hx.le.trans hu.1) hu.1).trans c
  rw [intervalIntegral.integral_const, smul_eq_mul] at b
  linarith only [b, div_mul_cancel₀ (∫ w in (0:ℝ)..x, p.y w) hx.ne']

lemma den_pos {u : ℝ} (hu : u ∈ unitI) : 0 < 1-p.a*u :=
  sub_pos.mpr ((mul_le_of_le_one_right p.ha.1.le hu.2).trans_lt p.ha.2)

lemma kernel_mono : MonotoneOn (kernelP p.a) unitI := by
  intro u hu v hv h
  exact div_le_div_of_nonneg_left p.ha.1.le (den_pos p hv)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h p.ha.1.le) _)

lemma coeff_nonneg {x u : ℝ} (hx : 0 ≤ x) :
    0 ≤ p.B*(1-p.y x-p.cost*(1-p.a*u)) * ind (rho p x > p.cost*(1-p.a*u)) := by
  unfold ind
  split_ifs with h
  · rw [mul_one]
    exact mul_nonneg p.hB (sub_nonneg.mpr (h.le.trans (rho_le p hx)))
  · simp

lemma marginal_nonneg {x u : ℝ} (hx : 0 ≤ x) (hu : u ∈ unitI) : 0 ≤ marginal p x u :=
  mul_nonneg (div_nonneg p.ha.1.le (den_pos p hu).le)
    (add_nonneg zero_le_one (coeff_nonneg p hx))

/-- The marginal score is increasing in both arguments (free-order.tex, §local). -/
lemma marginal_mono {x z u v : ℝ} (hx : 0 ≤ x) (h : x ≤ z)
    (hu : u ∈ unitI) (hv : v ∈ unitI) (h' : u ≤ v) :
    marginal p x u ≤ marginal p z v := by
  apply mul_le_mul (kernel_mono p hu hv h') _ (add_nonneg zero_le_one (coeff_nonneg p hx))
    (div_nonneg p.ha.1.le (den_pos p hv).le)
  apply add_le_add_right
  have hc := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h' p.ha.1.le) 1) p.hc.1.le
  by_cases a : rho p x > p.cost*(1-p.a*u)
  · have b := hc.trans_lt (a.trans_le (rho_mono p hx (hx.trans h) h))
    simp only [ind, ite_eq_left a, ite_eq_left b, mul_one]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_le_sub_left (p.anti hx (hx.trans h) h) _) hc) p.hB
  · rw [show ind (rho p x > p.cost*(1-p.a*u)) = 0 from ite_eq_right a, mul_zero]
    exact coeff_nonneg p (hx.trans h)

lemma int_marginal {x t u : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : t ≤ u) (hu : u ≤ 1) :
    IntervalIntegrable (marginal p x) volume t u := by
  have m : MonotoneOn (marginal p x) unitI := fun _ hv _ hw => marginal_mono p hx le_rfl hv hw
  exact (m.mono (by rw [uIcc_of_le h]; exact Icc_subset_Icc ht hu)).intervalIntegrable

lemma convex_score {x : ℝ} (hx : 0 ≤ x) : ConvexOn ℝ unitI (p.f x) :=
  convex_primitive _ (fun _ hv _ hw => marginal_mono p hx le_rfl hv hw)

lemma diff_score {x t u : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : t ≤ u) (hu : u ≤ 1) :
    p.f x u - p.f x t = ∫ w in t..u, marginal p x w := by
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (int_marginal p hx le_rfl ht (h.trans hu)) (int_marginal p hx ht h hu)).symm

lemma increasing_differences {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) (hu : u ≤ 1) :
    MonotoneOn (fun x => p.f x u - p.f x t) (Ici 0) := by
  intro x hx z hz h'
  dsimp only
  rw [diff_score p hx ht h hu, diff_score p hz ht h hu]
  exact intervalIntegral.integral_mono_on h (int_marginal p hx ht h hu)
    (int_marginal p hz ht h hu)
    fun w hw => marginal_mono p hx h' ⟨ht.trans hw.1, hw.2.trans hu⟩
      ⟨ht.trans hw.1, hw.2.trans hu⟩ le_rfl

@[simp] lemma score_zero (x : ℝ) : p.f x 0 = 0 := by simp [LocalScore.f]

lemma score_mono {t : ℝ} (ht : t ∈ unitI) : MonotoneOn (fun x => p.f x t) (Ici 0) := by
  simpa only [score_zero, sub_zero] using increasing_differences p le_rfl ht.1 ht.2

lemma int_score {x z t : ℝ} (hx : 0 ≤ x) (h : x ≤ z) (ht : t ∈ unitI) :
    IntervalIntegrable (fun w => p.f w t) volume x z :=
  ((score_mono p ht).mono (by rw [uIcc_of_le h]; exact fun u hu => hx.trans hu.1)).intervalIntegrable


def lip := kernelP p.a 1 * (1+p.B)
lemma lip_pos : 0 < lip p :=
  mul_pos (div_pos p.ha.1 (den_pos p ⟨zero_le_one, le_rfl⟩)) (by linarith [p.hB])

lemma marginal_upper {x u : ℝ} (hx : 0 ≤ x) (hu : u ∈ unitI) :
    marginal p x u ≤ (1+p.B)*kernelP p.a u - p.B*p.cost*p.a := by
  have hc := (mul_le_of_le_one_left (den_pos p hu).le p.hc.2).trans
    (sub_le_self 1 (mul_nonneg p.ha.1.le hu.1))
  have b : p.B*(1-p.y x-p.cost*(1-p.a*u)) * ind (rho p x > p.cost*(1-p.a*u)) ≤
      p.B*(1-p.cost*(1-p.a*u)) := by
    unfold ind
    split_ifs
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_self _ (p.hy hx).1) le_rfl) p.hB
    · rw [mul_zero]
      exact mul_nonneg p.hB (sub_nonneg.mpr hc)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right b 1)
    (show 0 ≤ kernelP p.a u from div_nonneg p.ha.1.le (den_pos p hu).le))
  apply le_of_eq
  unfold kernelP
  have := den_pos p hu
  field_simp
  ring

lemma score_lip {x t u : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : t ≤ u) (hu : u ≤ 1) :
    p.f x u - p.f x t ∈ Icc 0 ((u-t)*lip p) := by
  rw [diff_score p hx ht h hu]
  refine ⟨intervalIntegral.integral_nonneg h (fun w hw =>
    marginal_nonneg p hx ⟨ht.trans hw.1, hw.2.trans hu⟩), ?_⟩
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on h (int_marginal p hx ht h hu) intervalIntegrable_const
  intro w hw
  have hw' : w ∈ unitI := ⟨ht.trans hw.1, hw.2.trans hu⟩
  apply (marginal_upper p hx hw').trans
  unfold lip
  rw [mul_comm (kernelP p.a 1)]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg p.hB p.hc.1.le) p.ha.1.le)).trans
    (mul_le_mul_of_nonneg_left (kernel_mono p hw' ⟨zero_le_one,le_rfl⟩ hw'.2) (by linarith [p.hB]))

lemma tail_f {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ unitI) :
    p.f x t ≤ (1+p.B)*(-log (1-p.a*t)) - p.B*p.cost*p.a*t := by
  have i : IntervalIntegrable (kernelP p.a) volume 0 t :=
    ((kernel_mono p).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  have k : (∫ w in (0:ℝ)..t, kernelP p.a w) = -log (1-p.a*t) := by
    have d : ∀ w ∈ uIcc (0:ℝ) t, HasDerivAt (fun v => -log (1-p.a*v)) (kernelP p.a w) w := by
      intro w hw
      rw [uIcc_of_le ht.1] at hw
      have hh := den_pos p (u := w) ⟨hw.1, hw.2.trans ht.2⟩
      convert (((hasDerivAt_id' w).const_mul p.a).const_sub 1 |>.log hh.ne').neg using 1
      unfold kernelP
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt d i
  have b := intervalIntegral.integral_mono_on ht.1
    (int_marginal p hx le_rfl ht.1 ht.2)
    ((i.const_mul (1+p.B)).sub (intervalIntegrable_const (c := p.B*p.cost*p.a)))
    (fun w hw => marginal_upper p hx ⟨hw.1, hw.2.trans ht.2⟩)
  rw [intervalIntegral.integral_sub (i.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, k, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm t] at b
  exact b

def tail (X : ℝ) := (1+p.B)*X*(-log (1-p.a/X)) - p.B*p.cost*p.a

lemma score_tail {x t X : ℝ} (hx : 0 ≤ x) (hX : 1 ≤ X) (ht : 0 ≤ t) (hb : t ≤ 1/X) :
    p.f x t ≤ t * tail p X := by
  have pos : 0 < X := zero_lt_one.trans_le hX
  have ho : 1/X ∈ unitI := ⟨by positivity, (div_le_one pos).mpr hX⟩
  have w := (le_div_iff₀ pos).mp hb
  have h := (convex_score p hx).2 (show (0:ℝ) ∈ unitI from ⟨le_rfl, zero_le_one⟩)
    ho (sub_nonneg.mpr w) (mul_nonneg ht pos.le) (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, score_zero, mul_one_div, mul_div_cancel_right₀ _ pos.ne'] at h
  apply h.trans
  apply le_trans (mul_le_mul_of_nonneg_left (tail_f p hx ho) (mul_nonneg ht pos.le))
  unfold tail
  rw [mul_one_div]
  apply le_of_eq
  field_simp

end Sharp.FO.Polygon

