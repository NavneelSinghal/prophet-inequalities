module

public import ProphetSecretary.Proofs.Prices.AreaBounds
public import ProphetSecretary.Proofs.Prices.MovementDuration
public import ProphetSecretary.Proofs.Prices.Ranges
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on the integral of the negative log CDF, ran.tex:294–308.
We integrate directly in the amount variable. Below a the CDF is
constant, and between q and one the logarithm increases at least as
fast as the identity. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Ordinary
open Game Area

variable {E : Normal} {x y : ℝ}

private theorem F_mono (h : E.valid) : Monotone E.F := by
  have := sample_prob (obound h)
  exact fun _ _ hxy => measureReal_mono (fun _ hw => hw.trans hxy)

private theorem q_le_F (h : E.valid) (hx : 0 ≤ x) : E.q ≤ E.F x := by
  have := sample_prob (obound h)
  exact measureReal_mono (fun _ hw => le_trans hw.le hx)

private theorem F_pos (h : E.valid) (hx : 0 ≤ x) : 0 < E.F x :=
  (q_range h).1.trans_le (q_le_F h hx)

private theorem F_low (h : E.valid) (hx : x ∈ Ico 0 E.a) : E.F x = E.q := by
  refine measureReal_congr ?_
  filter_upwards [ordinary_gap h] with z hz
  exact ⟨fun hle => hz.resolve_right (fun ha => hx.2.not_ge (ha.trans hle)),
    fun h0 => le_trans h0.le hx.1⟩

private theorem int_F (h : E.valid) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, E.F t) = E.G.excess 1 x := by
  have hi := excess_int h x
  have hu : (fun z => pos (x-E.O z)) ≤ᵐ[E.ordinary.sample] fun _ => x :=
    .of_forall fun z => max_le (sub_le_self _ (E.ordinary.M_nonneg z)) hx
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := x) E.F x
  rw [sub_self,sub_zero] at he
  rw [← he,excess h,hi.integral_eq_integral_Ioc_meas_le
    (.of_forall fun _ => le_max_right _ _) hu,intervalIntegral.integral_of_le hx]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  refine measureReal_congr (.of_forall fun z => ?_)
  change E.O z ≤ x-t ↔ t ≤ max (x-E.O z) 0
  rw [le_max_iff,or_iff_left ht.1.not_ge,le_sub_comm]

private theorem mean_eq (h : E.valid) :
    (∫ t in (0:ℝ)..E.G.V, 1-E.F t) = E.Mo := by
  have := sample_prob (obound h)
  have he : E.G.excess 1 E.G.V = E.G.V - E.Mo := by
    rw [excess h]
    refine Eq.trans (integral_congr_ae (g := fun z => E.G.V-E.O z) ?_) ?_
    · exact (O_le h).mono fun _ hz => max_eq_left (sub_nonneg.mpr hz)
    · rw [integral_sub (integrable_const _) (O_int h),integral_const,probReal_univ,one_smul]
      rfl
  rw [intervalIntegral.integral_sub intervalIntegrable_const (F_mono h).intervalIntegrable,
    intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero,int_F h (bound h).1,he,sub_sub_cancel]

private def ell (E : Normal) (x : ℝ) := -log (E.F x)

private theorem ell_mem (h : E.valid) (hx : 0 ≤ x) : ell E x ∈ Icc 0 E.rate :=
  ⟨neg_nonneg.mpr (log_nonpos (F_pos h hx).le (F_le h x)),
    neg_le_neg (log_le_log (q_range h).1 (q_le_F h hx))⟩

private theorem ell_int (h : E.valid) (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (ell E) volume x y := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  intro s hs t _ hst
  exact neg_le_neg (log_le_log (F_pos h (hx.trans hs.1)) (F_mono h hst))

private theorem flat (h : E.valid) {f : ℝ → ℝ} :
    (∫ t in (0:ℝ)..E.a, f (E.F t)) = f E.q * E.a := by
  have ha := ((d_pos h).trans (d_lt h)).le
  rw [intervalIntegral.integral_of_le ha,← restrict_Ioo_eq_restrict_Ioc]
  have he : EqOn (fun t => f (E.F t)) (fun _ => f E.q) (Ioo 0 E.a) :=
    fun _ ht => congrArg f (F_low h (Ioo_subset_Ico_self ht))
  rw [setIntegral_congr_fun measurableSet_Ioo he,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioo,sub_zero,max_eq_left ha,mul_comm]

private theorem K_split (h : E.valid) (ha : E.a ≤ E.G.V) :
    E.KO = E.rate * E.a + ∫ x in E.a..E.G.V, ell E x := by
  have ha₀ := ((d_pos h).trans (d_lt h)).le
  change (∫ x in (0:ℝ)..E.G.V, ell E x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ell_int h le_rfl ha₀) (ell_int h ha₀ ha)]
  exact congrArg (· + _) (flat h (f := fun t => -log t))

private theorem mean_bound (h : E.valid) (ha : E.a ≤ E.G.V) :
    E.Mo ≤ E.KO - (E.rate - (1-E.q))*E.a := by
  have ha₀ := ((d_pos h).trans (d_lt h)).le
  have hi (x y : ℝ) : IntervalIntegrable (fun t => 1-E.F t) volume x y :=
    intervalIntegrable_const.sub (F_mono h).intervalIntegrable
  have ht := intervalIntegral.integral_mono_on ha (hi _ _) (ell_int h ha₀ ha)
    (fun x hx => show 1 - E.F x ≤ -log (E.F x) by
      linarith only [log_le_sub_one_of_pos (F_pos h (ha₀.trans hx.1))])
  have he : (∫ x in (0:ℝ)..E.a, 1-E.F x) = (1-E.q)*E.a :=
    flat h (f := fun t => 1-t)
  rw [← mean_eq h,K_split h ha,← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 E.a) (hi E.a E.G.V),he]
  linarith only [ht]

private theorem K_mean (h : E.valid) : E.KO ≤ E.Mo / T₀ E.rate := by
  have hv := (bound h).1
  rw [le_div_iff₀' (Movement.T₀_pos _),← mean_eq h]
  change T₀ E.rate * (∫ t in (0:ℝ)..E.G.V, ell E t) ≤ _
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hv ((ell_int h le_rfl hv).const_mul _)
    (intervalIntegrable_const.sub (F_mono h).intervalIntegrable) ?_
  intro t ht
  obtain ⟨hl,hu⟩ := ell_mem h ht.1
  refine le_trans (mul_le_mul_of_nonneg_right (T₀_antitone hu) hl) ?_
  rcases hl.eq_or_lt with he|hp
  · rw [← he,mul_zero]
    exact sub_nonneg.mpr (F_le h t)
  rw [T₀_eq hp,div_mul_cancel₀ _ hp.ne',ell,neg_neg,exp_log (F_pos h ht.1)]

private theorem log_bound (h : E.valid) (hx : 0 ≤ x) :
    ell E x ≤ E.rate - (E.F x-E.q) := by
  have hp := F_pos h hx
  have hq := (q_range h).1
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hl
  have hu : E.q / E.F x - 1 ≤ E.q-E.F x := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr (q_le_F h hx)) (sub_nonneg.mpr (F_le h x))]
  unfold ell Normal.rate
  linarith only [hl,hu]

private theorem K_top (h : E.valid) (hb : E.d < top E) :
    E.KO ≤ (data E).lb*E.G.V + (E.rate-(data E).lb)*top E - (data E).I/c := by
  have ht := ((d_pos h).trans hb).le
  have hv := top_le h
  have he : (data E).lb = ell E (top E) := by rw [Data.lb,z_eq h,sub_sub_cancel]; rfl
  have hi := (F_mono h).intervalIntegrable (a := 0) (b := top E) (μ := volume)
  have hl := intervalIntegral.integral_mono_on ht (ell_int h le_rfl ht)
    (intervalIntegrable_const.sub (hi.sub intervalIntegrable_const)) (fun _ hx => log_bound h hx.1)
  have hu : (∫ x in top E..E.G.V, ell E x) ≤ (E.G.V-top E)*(data E).lb := by
    refine le_trans (intervalIntegral.integral_mono_on hv (ell_int h ht hv)
      (intervalIntegrable_const (c := (data E).lb)) ?_) ?_
    · intro x hx
      rw [he]
      exact neg_le_neg (log_le_log (F_pos h ht) (F_mono h hx.1))
    · rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.sub intervalIntegrable_const),
    intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,int_F h ht] at hl
  change (∫ x in (0:ℝ)..E.G.V, ell E x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (ell_int h le_rfl ht)
    (ell_int h ht hv),area_eq h,mul_div_cancel_left₀ _ c_pos.ne']
  linarith only [hl,hu]

theorem K_bounds (h : E.valid) (hb : E.d < top E) :
    let u := data E
    u.K ∈ Icc (u.l*u.a) (min (u.l*u.V)
      (min (u.Mo/T₀ u.l) (u.lb*u.V+(u.l-u.lb)*u.b-u.I/u.g))) ∧
    u.Mo ≤ u.K-(u.l-u.w)*u.a := by
  have ha := (a_le h hb (top_support h)).trans (top_le h)
  have hv := (bound h).1
  refine ⟨⟨?_,le_min ?_ (le_min (K_mean h) (K_top h hb))⟩,?_⟩
  · change E.rate * E.a ≤ E.KO
    rw [K_split h ha]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ha
      (fun x hx => (ell_mem h (((d_pos h).trans (d_lt h)).le.trans hx.1)).1))
  · change (∫ x in (0:ℝ)..E.G.V, ell E x) ≤ E.rate * E.G.V
    refine (intervalIntegral.integral_mono_on hv (ell_int h le_rfl hv)
      intervalIntegrable_const (fun _ hx => (ell_mem h hx.1).2)).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  · change E.Mo ≤ E.KO - (E.rate-(data E).w)*E.a
    rw [Data.w,q_eq h]
    exact mean_bound h ha

end Sharp.Prices.Ordinary
