module

public import ProphetSecretary.Proofs.IID.FinitePoissonDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Transform finite draws to decreasing Poisson ranks. The same inverse tail
gives the law of a single draw and of the largest of n draws on the part
above the deterministic offer. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite
open scoped Ranked

variable {n m : ℕ} {R d : ℝ} {ν μ : Law}

private def rankEnd (n : ℕ) (p : ℝ) := -log (1-p)*((n:ℝ)-1)

private theorem w_end (hn : 2 ≤ n) {p : ℝ} (hp : p < 1) :
    w n (rankEnd n p) = 1-p := by
  have hh := denom_pos hn
  unfold w rankEnd
  rw [neg_mul,neg_neg,mul_div_cancel_right₀ _ hh.ne',exp_log (sub_pos.mpr hp)]

private theorem w_zero (n : ℕ) : w n 0 = 1 := by simp [w]

private def reward (n : ℕ) (ν : Law) (v : ℝ) := Tail.quantile ν (1-w n v)

private theorem reward_meas (n : ℕ) (ν : Law) [IsFiniteMeasure ν] :
    Measurable (reward n ν) :=
  (Tail.measurable_quantile ν).comp (measurable_const.sub
    ((measurable_id.neg.div_const _).exp))

private theorem axis_pos (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v) : 0 < 1-w n v :=
  sub_pos.mpr ((w_anti hn hv).trans_eq (w_zero n))

private theorem reward_anti [IsFiniteMeasure ν] (hn : 2 ≤ n) :
    AntitoneOn (reward n ν) (Ioo 0 R) := by
  intro v hv u hu h
  have hl := sub_le_sub_left ((w_anti hn).antitone h) 1
  unfold reward
  rw [Tail.quantile,Tail.quantile,ite_eq_left (axis_pos hn hu.1),ite_eq_left (axis_pos hn hv.1)]
  apply csSup_le_csSup (Tail.bounded ν (axis_pos hn hv.1)) (insert_nonempty _ _)
  rintro x (rfl | hx)
  · exact mem_insert _ _
  exact Or.inr (hl.trans_lt hx)

private def orderDensity (n m : ℕ) (v : ℝ) :=
  (m:ℝ) * w n v ^ (m-1) * density n v

private theorem order_cont (n m : ℕ) : Continuous (orderDensity n m) :=
  (continuous_const.mul (((continuous_id.neg.div_const _).rexp).pow _)).mul
    (density_continuous n)

private theorem order_nn (hn : 2 ≤ n) (m : ℕ) (v : ℝ) : 0 ≤ orderDensity n m v :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (w_pos n v).le _)) (density_pos hn v).le

private theorem order_integral (n m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∫ v in Ioo 0 b, orderDensity n m v) = 1 - w n b ^ m := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb]
  have hd (v : ℝ) (_ : v ∈ uIcc 0 b) :
      HasDerivAt (fun z => -(w n z ^ m)) (orderDensity n m v) v := by
    simpa only [Pi.neg_def,Pi.pow_def,mul_neg,neg_neg,orderDensity] using
      ((w_deriv n v).pow m).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((order_cont n m).intervalIntegrable _ _),w_zero,one_pow]
  ring

private def orderLaw (n m : ℕ) (R : ℝ) : Law :=
  (volume.restrict (Ioo 0 R)).withDensity (fun v => ENNReal.ofReal (orderDensity n m v))

private theorem order_apply (hn : 2 ≤ n) (m : ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    {b : ℝ} (hb : 0 ≤ b) (he : A ∩ Ioo 0 R = Ioo 0 b) :
    orderLaw n m R A = ENNReal.ofReal (1-w n b ^ m) := by
  rw [orderLaw,withDensity_apply _ hA,Measure.restrict_restrict hA,he,← order_integral _ _ hb,
    ofReal_integral_eq_lintegral_ofReal _ (.of_forall (order_nn hn m))]
  exact ((order_cont n m).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

private theorem order_finite (hn : 2 ≤ n) (m : ℕ) (hR : 0 ≤ R) :
    IsFiniteMeasure (orderLaw n m R) := by
  constructor
  rw [order_apply hn m MeasurableSet.univ hR (univ_inter _)]
  exact ENNReal.ofReal_lt_top

private theorem pushed_cdf [IsFiniteMeasure ν] (hn : 2 ≤ n) (m : ℕ)
    (hR : 0 < R) (he : w n R = 1-ν.real univ) (hnn : ∀ᵐ x ∂ν, 0 ≤ x) (z : ℝ) :
    ((orderLaw n m R).map (reward n ν)).real (Iic z) =
      (1-ν.real (Ioi z))^m - w n R ^ m := by
  have hm := reward_meas n ν
  have := order_finite hn m hR.le
  have hl : ν.real (Ioi z) ≤ ν.real univ := measureReal_mono (subset_univ _)
  have hz1 : ν.real (Ioi z) < 1 := by linarith [w_pos n R]
  let b := rankEnd n (ν.real (Ioi z))
  have hb : w n b = 1-ν.real (Ioi z) := w_end hn hz1
  have hb0 : 0 ≤ b := (w_anti hn).le_iff_ge.mp (by
    rw [hb,w_zero]; exact sub_le_self _ measureReal_nonneg)
  have hbR : b ≤ R := (w_anti hn).le_iff_ge.mp (by
    rw [hb,he]; exact sub_le_sub_left hl _)
  have hs : reward n ν ⁻¹' Ioi z ∩ Ioo 0 R = Ioo 0 b := by
    ext v
    rcases lt_or_ge z 0 with hz|hz
    · have hq : ν.real (Ioi z) = ν.real univ := by
        unfold Measure.real
        exact congrArg ENNReal.toReal (measure_congr (hnn.mono fun _ hx =>
          iff_of_true (hz.trans_le hx) trivial))
      rw [show b = R from (w_anti hn).injective (by rw [hb,he,hq])]
      exact and_iff_right (hz.trans_le (Tail.quantile_nn ν (1-w n v)))
    have hh (hv : 0 < v) : z < reward n ν v ↔ v < b := by
      rw [reward,Tail.strict_tail ν hz (axis_pos hn hv),← (show w n b < w n v ↔ v < b from (w_anti hn).lt_iff_gt),hb]
      constructor <;> intro ha <;> linarith
    exact ⟨fun h => ⟨h.2.1,(hh h.2.1).mp h.1⟩,
      fun h => ⟨(hh h.1).mpr h.2,h.1,h.2.trans_le hbR⟩⟩
  have hw (v : ℝ) (hv : 0 ≤ v) : 0 ≤ 1 - w n v ^ m :=
    sub_nonneg.mpr (pow_le_one₀ (w_pos n v).le (((w_anti hn).antitone hv).trans_eq (w_zero n)))
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,Measure.real,Measure.real,
    Measure.map_apply hm MeasurableSet.univ,preimage_univ,Measure.map_apply hm measurableSet_Ioi,
    order_apply hn m MeasurableSet.univ hR.le (univ_inter _),
    order_apply hn m (hm measurableSet_Ioi) hb0 hs,ENNReal.toReal_ofReal (hw R hR.le),
    ENNReal.toReal_ofReal (hw b hb0),hb]
  ring

private theorem single_law [IsFiniteMeasure ν] (hn : 2 ≤ n) (hR : 0 < R)
    (he : w n R = 1-ν.real univ) (hnn : ∀ᵐ x ∂ν, 0 ≤ x) :
    ((volume.restrict (Ioo 0 R)).withDensity (fun v => ENNReal.ofReal (density n v))).map
      (reward n ν) = ν := by
  have := order_finite hn 1 hR.le
  have hh : orderDensity n 1 = density n := by ext v; simp [orderDensity]
  rw [← hh]
  change (orderLaw n 1 R).map _ = _
  apply Measure.ext_of_Iic
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((orderLaw n 1 R).map _).real _ = ν.real _
  rw [pushed_cdf hn 1 hR he hnn,← compl_Ioi,measureReal_compl measurableSet_Ioi,he,pow_one,pow_one]
  ring

private theorem top_cdf (hμ : Offer μ) (d z : ℝ) (n : ℕ) :
    ((Measure.pi (fun _ : Fin n => μ)).map (top d)).real (Iic z) =
      if z < d then 0 else (1-μ.real (Ioi z))^n := by
  have := hμ.1
  have hi := top_integrable (X:=fun _ : Fin n => μ) (fun _ => hμ) d
  rw [Measure.real,Measure.map_apply_of_aemeasurable hi.aemeasurable measurableSet_Iic]
  split
  next hz =>
    rw [show (top (n:=n) d) ⁻¹' Iic z = ∅ from eq_empty_of_forall_notMem
      (fun x hx => hz.not_ge (le_trans
        (le_csSup (((finite_range x).insert d).bddAbove) (mem_insert _ _)) hx)),
      measure_empty,ENNReal.toReal_zero]
  next hz =>
    have he : (top (n:=n) d) ⁻¹' Iic z = univ.pi (fun _ : Fin n => Iic z) := by
      ext w
      simp only [mem_preimage,Set.mem_pi,mem_univ,forall_true_left,mem_Iic]
      constructor
      · intro hh i
        exact (le_csSup (((finite_range w).insert d).bddAbove)
          (show w i ∈ insert d (range w) from Or.inr ⟨i,rfl⟩)).trans hh
      · intro hh
        refine csSup_le (insert_nonempty _ _) ?_
        rintro _ (rfl | ⟨i,rfl⟩)
        · exact le_of_not_gt hz
        exact hh i
    rw [he,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.toReal_pow,← probReal_compl_eq_one_sub measurableSet_Ioi,compl_Ioi]
    rfl

private theorem top_law (hn : 2 ≤ n) (hd : 0 ≤ d) (hμ : Offer μ) (hR : 0 < R)
    (he : w n R = 1-(μ.restrict (Ioi d)).real univ) :
    (Measure.pi (fun _ : Fin n => μ)).map (top d) =
      ENNReal.ofReal (w n R ^ n) • Measure.dirac d +
      (orderLaw n n R).map (reward n (μ.restrict (Ioi d))) := by
  have := hμ.1
  have := order_finite hn n hR.le
  have hnn : ∀ᵐ x ∂μ.restrict (Ioi d), 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hd.trans (le_of_lt hx)
  apply Measure.ext_of_Iic
  intro z
  have hi := top_integrable (X:=fun _ : Fin n => μ) (fun _ => hμ) d
  have := (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mpr inferInstance
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
    rw [add_apply,smul_apply,smul_eq_mul]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      measure_ne_top _ _⟩)).mp
  rw [add_apply,smul_apply,smul_eq_mul,ENNReal.toReal_add (by finiteness)
    (measure_ne_top _ _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (w_pos n R).le _),
    Measure.dirac_apply' _ measurableSet_Iic,← measureReal_def,← measureReal_def]
  rw [top_cdf hμ,pushed_cdf hn n hR he hnn,measureReal_restrict_apply measurableSet_Ioi]
  split
  next hz =>
    rw [indicator_of_notMem (show d ∉ Iic z from hz.not_ge),
      inter_eq_right.mpr (Ioi_subset_Ioi hz.le),he]
    simp [Measure.real]

  next hz =>
    rw [indicator_of_mem (show d ∈ Iic z from le_of_not_gt hz),
      inter_eq_left.mpr (Ioi_subset_Ioi (le_of_not_gt hz))]
    simp

private theorem prophet (hn : 2 ≤ n) (hd : 0 ≤ d) (hμ : Offer μ) (hR : 0 < R)
    (he : w n R = 1-(μ.restrict (Ioi d)).real univ) :
    P μ d n = exp (-R) * (w n R * d) +
      ∫ v in Ioo 0 R, Ranked.win v *
        ((n:ℝ)*density n v*reward n (μ.restrict (Ioi d)) v) := by
  have := hμ.1
  let y := reward n (μ.restrict (Ioi d))
  have hm : Measurable y := reward_meas _ _
  have ht := top_integrable (X:=fun _ : Fin n => μ) (fun _ => hμ) d
  have hi : Integrable id ((Measure.pi (fun _ : Fin n => μ)).map (top d)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable ht.aemeasurable).mpr ht
  have hl := top_law hn hd hμ hR he
  rw [hl] at hi
  have hw (v : ℝ) : w n v ^ (n-1) = exp (-v) := by
    rw [w,← exp_nat_mul,Nat.cast_sub (show 1 ≤ n from le_trans (by decide) hn),Nat.cast_one,
      mul_div_cancel₀ _ (denom_pos hn).ne']
  have hu : w n R ^ n = exp (-R) * w n R := by
    rw [← hw,← pow_succ,Nat.sub_add_cancel (show 1 ≤ n from le_trans (by decide) hn)]
  change (∫ x, id (top d x) ∂Measure.pi (fun _ : Fin n => μ)) = _
  rw [← integral_map ht.aemeasurable measurable_id.aestronglyMeasurable,hl,
    integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,integral_smul_measure,
    integral_dirac,integral_map hm.aemeasurable measurable_id.aestronglyMeasurable,
    ENNReal.toReal_ofReal (pow_nonneg (w_pos n R).le _),hu,smul_eq_mul,mul_assoc,id_eq,orderLaw,
    integral_withDensity_eq_integral_toReal_smul (order_cont n n).measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul,ENNReal.toReal_ofReal (order_nn hn _ _),id_eq,orderDensity,hw]
  unfold y Ranked.win
  ring

theorem transform_exists (n : ℕ) (hn : 2 ≤ n) (d : ℝ) (μ : Law) (hd : 0 ≤ d)
    (hμ : Offer μ) (_hr : ∀ᵐ x ∂μ, x = 0 ∨ d < x)
    (hp : 0 < μ (Ioi d)) (hq : μ (Ioi d) < 1) :
    ∃ I : Ranked, ∃ y : ℝ → ℝ, Transform n d μ I y ∧ I.game.P = P μ d n := by
  have := hμ.1
  let ν := μ.restrict (Ioi d)
  let R := rankEnd n (ν.real univ)
  have hp' : 0 < ν.real univ := by
    unfold ν
    rw [Measure.real,Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hq' : ν.real univ < 1 := by
    unfold ν
    rw [Measure.real,Measure.restrict_apply_univ,← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hq
  have he : w n R = 1-ν.real univ := w_end hn hq'
  have hR : 0 < R := (w_anti hn).lt_iff_gt.mp (by rw [he,w_zero]; linarith)
  have hnn : ∀ᵐ x ∂ν, 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hd.trans (le_of_lt hx)
  let y := reward n ν
  let x := fun v => (n:ℝ)*density n v*y v
  have hm : Measurable y := reward_meas _ _
  have hl := single_law hn hR he hnn
  have hy (v : ℝ) (hv : v ∈ Ioo 0 R) : d < y v := by
    rw [show y v = Tail.quantile ν (1-w n v) from rfl,
      Tail.strict_tail ν hd (axis_pos hn hv.1)]
    have hc : ν.real (Ioi d) = ν.real univ := by
      unfold ν
      rw [measureReal_restrict_apply measurableSet_Ioi,inter_self,Measure.real,Measure.real,
        Measure.restrict_apply_univ]
    rw [hc]
    linarith [(w_anti hn hv.2)]
  have hx (v : ℝ) (hv : v ∈ Ioo 0 R) : w n R * d < x v := by
    have hu : w n R ≤ (n:ℝ)*density n v := by
      refine ((w_anti hn hv.2).le).trans ?_
      unfold density
      rw [← mul_div_assoc,le_div_iff₀ (denom_pos hn)]
      linarith [w_pos n v]
    exact (mul_lt_mul_of_pos_left (hy v hv) (w_pos _ _)).trans_le
      (mul_le_mul_of_nonneg_right hu (hd.trans (hy v hv).le))
  have ha : AntitoneOn x (Ioo 0 R) := by
    intro v hv u hu h
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((w_anti hn).antitone h)
        (denom_pos hn).le) (Nat.cast_nonneg _))
      (reward_anti hn hv hu h) (hd.trans (hy u hu).le)
      (mul_nonneg (Nat.cast_nonneg _) (density_pos hn v).le)
  have hi : IntegrableOn x (Ioo 0 R) := by
    have ht : Integrable y ((volume.restrict (Ioo 0 R)).withDensity
        (fun v => ENNReal.ofReal (density n v))) := by
      apply (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mp
      rw [show y = reward n ν from rfl,hl]
      exact hμ.2.2.restrict
    rw [integrable_withDensity_iff_integrable_smul' (density_continuous n).measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at ht
    simpa only [x,mul_assoc,smul_eq_mul,ENNReal.toReal_ofReal (density_pos hn _).le]
      using! ht.const_mul (n:ℝ)
  let I : Ranked := ⟨w n R * d,R,x,mul_nonneg (w_pos _ _).le hd,hR,
    (measurable_const.mul (density_continuous n).measurable).mul hm,ha,
    (ae_restrict_mem measurableSet_Ioo).mono hx,hi⟩
  refine ⟨I,y,⟨hm,hl,.of_forall fun _ => rfl,rfl⟩,?_⟩
  rw [I.prophet_value,prophet hn hd hμ hR he]
  rfl

end Sharp.IID.FinitePoisson
