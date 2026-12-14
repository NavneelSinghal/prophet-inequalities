module

public import ProphetSecretary.Proofs.FO.ArrivalDrops
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Winning probabilities and the normalization in free-order.tex lines 222–259 and
lines 340–355. The same product-measure calculation applies later to the random
arrival times paired with the offers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}


section Comparison

variable {α : Type} [MeasurableSpace α]

def beats (i : Fin n) (B : Fin n → α → Set α) :=
  {x : Fin n → α | ∀ j, j ≠ i → x j ∈ B j (x i)}

theorem beats_meas (i : Fin n) (B : Fin n → α → Set α)
    (hB : ∀ j, MeasurableSet {z : α × α | z.2 ∈ B j z.1}) :
    MeasurableSet (beats i B) := by
  unfold beats
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact (hB j).preimage (f := fun x : Fin n → α => (x i, x j)) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

theorem beats_int (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) (B : Fin n → α → Set α)
    (hB : ∀ j, MeasurableSet {z : α × α | z.2 ∈ B j z.1})
    {w : α → ℝ} (hw : Integrable w (μ i)) :
    Integrable ((beats i B).indicator (fun x => w (x i))) (Measure.pi μ) :=
  ((measurePreserving_eval μ i).integrable_comp_of_integrable hw).indicator (beats_meas i B hB)

theorem beats_integral (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) (B : Fin n → α → Set α)
    (hB : ∀ j, MeasurableSet {z : α × α | z.2 ∈ B j z.1})
    {w : α → ℝ} (hw : Integrable w (μ i)) :
    (∫ x, (beats i B).indicator (fun x => w (x i)) x ∂Measure.pi μ) =
    ∫ y, w y * ∏ j ∈ Finset.univ.erase i, (μ j).real (B j y) ∂μ i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => α) i).symm
    let W := (beats i B).indicator (fun x => w (x i))
    have mp := (measurePreserving_piFinSuccAbove μ i).symm _
    have hi : Integrable (fun z => W (e z)) ((μ i).prod <| Measure.pi fun j => μ (i.succAbove j)) :=
      mp.integrable_comp_of_integrable (beats_int μ i B hB hw)
    rw [← mp.integral_comp' W, integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    let s := univ.pi (fun j : Fin n => B (i.succAbove j) y)
    have hs : MeasurableSet s := by
      exact (measurableSet_pi (to_countable _)).mpr (Or.inl fun j _ =>
        (hB (i.succAbove j)).preimage (f := fun z : α => (y,z)) (measurable_const.prodMk measurable_id))
    have hw' : (fun x : Fin n → α => W (e (y,x))) = s.indicator (fun _ => w y) := by
      funext x
      have hh : e (y,x) ∈ beats i B ↔ x ∈ s := by
        simp [beats, e, s, i.forall_iff_succAbove, Set.mem_pi,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      simp only [W, indicator, hh]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    change (∫ x, W (e (y,x)) ∂Measure.pi (fun j => μ (i.succAbove j))) = _
    rw [hw', integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm, Measure.real,
      Measure.pi_pi, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_bij (fun j _ => i.succAbove j)
      (fun j _ => Finset.mem_erase.mpr ⟨i.succAbove_ne j, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h) ?_ (fun _ _ => rfl)
    intro j hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
    exact ⟨k, Finset.mem_univ _, hk⟩

end Comparison

def rank (μ : Law) (x : ℝ) := 1 - μ.real (Iic x)

theorem rank_cont (hX : Regular X) (i : Fin n) : Continuous (rank (X i)) := by
  have := prob hX i
  have := atomless hX i
  exact continuous_const.sub (cdf_cont _)

theorem rank_preserving (hX : Regular X) (i : Fin n) :
    MeasurePreserving (rank (X i)) (X i) uniform := by
  have := prob hX i
  have := atomless hX i
  have := uniform_prob
  have hm := (rank_cont hX i).measurable
  refine ⟨hm, Measure.ext_of_Iic _ _ fun p => ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (X i).real _ = uniform.real _
  by_cases hp : p ≤ 0
  · have h1 : (X i).real (rank (X i) ⁻¹' Iic p) = 0 := by
      rw [← measureReal_empty (μ := X i)]
      apply measureReal_congr
      filter_upwards [(hX.2.1.2.1 i).2.1] with x hx
      exact iff_of_false (fun h => (sub_pos.mpr (cdf_lt_one hX i hx)).not_ge
        (le_trans h hp)) (notMem_empty _)
    rw [h1, uniform, measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
      Ioc_eq_empty_of_le (inf_le_right.trans hp), measureReal_empty]
  by_cases hp' : 1 ≤ p
  · have h1 : rank (X i) ⁻¹' Iic p = univ := eq_univ_of_forall fun x =>
      le_trans (sub_le_self _ measureReal_nonneg) hp'
    have h2 : uniform.real (Iic p) = uniform.real univ := by
      apply measureReal_congr
      filter_upwards [uniform_mem] with u hu using iff_of_true (hu.2.trans hp') (mem_univ _)
    rw [h1, h2, probReal_univ, probReal_univ]
  have hq := cdf_quantile hX i (u := 1-p) (by constructor <;> linarith)
  have he : rank (X i) ⁻¹' Iic p =ᵐ[X i] Ici (quantile (X i) (1-p)) := by
    filter_upwards [(hX.2.1.2.1 i).2.1] with x hx
    change 1 - (X i).real (Iic x) ≤ p ↔ quantile (X i) (1-p) ≤ x
    rw [sub_le_comm, ← hq.2] -- the right side is simplified again below
    rw [quantile_cdf hX i hq.1]
    exact (cdf_strict hX i).le_iff_le hq.1 hx
  rw [measureReal_congr he, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    measureReal_congr Iio_ae_eq_Iic, hq.2, sub_sub_cancel,
    uniform_cdf ⟨(lt_of_not_ge hp).le, (lt_of_not_ge hp').le⟩]

def qualified (X : Family n) (i : Fin n) (b : ℝ) :=
  rank (X i) ⁻¹' Iic b

theorem qualified_meas (hX : Regular X) (i : Fin n) (b : ℝ) :
    MeasurableSet (qualified X i b) :=
  (rank_cont hX i).measurable measurableSet_Iic

theorem qualified_real (hX : Regular X) (i : Fin n) {b : ℝ} (hb : b ∈ Icc 0 1) :
    (X i).real (qualified X i b) = b :=
  ((rank_preserving hX i).measureReal_preimage measurableSet_Iic.nullMeasurableSet).trans
    (uniform_cdf hb)

theorem C_integral (hX : Regular X) (i : Fin n) {b : ℝ} (hb : 0 ≤ b) :
    Cᵢ X i b = ∫ y, (qualified X i b).indicator (fun _ => (1 : ℝ)) y *
      πwin X i (rank (X i) y) ∂X i := by
  let f := (Iic b).indicator (πwin X i)
  have he : Cᵢ X i b = ∫ p, f p ∂uniform := by
    unfold Cᵢ f
    rw [intervalIntegral.integral_of_le hb, integral_indicator measurableSet_Iic, uniform,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic]
    have he : Ioc 0 (1 ⊓ b) = Iic 1 ∩ Ioc 0 b := by
      rw [inter_comm, Ioc_inter_Iic, inf_comm]
    rw [he, ← Measure.restrict_restrict measurableSet_Iic]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h : 1 < x := lt_of_not_ge hx
    simp [πwin, h.le, not_le.mpr (zero_lt_one.trans h)]
  rw [he, ← (rank_preserving hX i).map_eq,
    integral_map (rank_cont hX i).measurable.aemeasurable
      ((pi_cont hX i).measurable.indicator measurableSet_Iic).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : rank (X i) y ∈ Iic b <;> simp [qualified, hy]

def strictWin (n : ℕ) := fun _ : Fin n => fun y : ℝ => Iio y

theorem strictWin_meas (j : Fin n) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ strictWin n j z.1} :=
  measurableSet_lt measurable_snd measurable_fst

theorem C_winner (hX : Regular X) (i : Fin n) {b : ℝ} (hb : 0 ≤ b) :
    Cᵢ X i b = ∫ x, (beats i (strictWin n)).indicator
      (fun x => (qualified X i b).indicator (fun _ => (1 : ℝ)) (x i)) x ∂Measure.pi X := by
  have := prob hX
  have := atomless hX
  rw [beats_integral X i (strictWin n) strictWin_meas
    ((integrable_const 1).indicator (qualified_meas hX i b)), C_integral hX i hb]
  apply integral_congr_ae
  filter_upwards [(hX.2.1.2.1 i).2.1] with y hy
  rw [rank, pi_at hX i hy]
  congr 1
  exact Finset.prod_congr rfl fun j _ => measureReal_congr Iio_ae_eq_Iic.symm

/-- Equation (border). A strict winner passing its own cutoff belongs to
the union of all passing events. This argument also handles ties. -/
theorem border (hX : Regular X) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, Cᵢ X i (b i)) ≤ 1 - ∏ i, max (1 - b i) 0 := by
  have := prob hX
  let s := univ.pi (fun i => (qualified X i (b i))ᶜ)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun i => (qualified_meas hX i _).compl
  have he : (Measure.pi X).real s = ∏ i, max (1-b i) 0 := by
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (X i).real (qualified X i (b i))ᶜ = _
    rw [qualified, ← preimage_compl, compl_Iic,
      (rank_preserving hX i).measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
      uniform, measureReal_restrict_apply measurableSet_Ioi]
    have hi : Ioi (b i) ∩ Ioc (0:ℝ) 1 = Ioc (b i) 1 :=
      Set.ext fun x => ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,(hb i).trans_lt h.1,h.2⟩⟩
    rw [hi, Real.volume_real_Ioc]
  let w := fun i => (qualified X i (b i)).indicator (fun _ => (1 : ℝ))
  have hi (i : Fin n) : Integrable (w i) (X i) :=
    (integrable_const _).indicator (qualified_meas hX i _)
  have hf i := beats_int X i (strictWin n) strictWin_meas (hi i)
  rw [← he, ← probReal_univ (μ := Measure.pi X), ← measureReal_compl hs,
    ← integral_indicator_one hs.compl]
  simp_rw [fun i => C_winner hX i (hb i)]
  rw [← integral_finsetSum _ (fun i _ => hf i)]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hf i))
    ((integrable_const 1).indicator hs.compl) fun x => ?_
  by_cases h : ∃ i, x ∈ beats i (strictWin n)
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i, indicator_of_mem hi]
    · by_cases hx : x i ∈ qualified X i (b i)
      · have hx' : x ∈ sᶜ := fun h => h i (mem_univ i) hx
        rw [show w i (x i) = 1 from indicator_of_mem hx _, indicator_of_mem hx']
        exact le_rfl
      · rw [show w i (x i) = 0 from indicator_of_notMem hx _]
        by_cases hxs : x ∈ s <;> simp [indicator, hxs]
    · intro j _ hj
      exact indicator_of_notMem (fun (hj' : x ∈ beats j (strictWin n)) =>
        (show x j < x i from hi j hj).not_ge (le_of_lt (hj' i hj.symm))) _
    · simp
  · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hx => h ⟨i,hx⟩) _]
    by_cases hxs : x ∈ s <;> simp [indicator, hxs]

theorem T_le_one (hX : Regular X) (ha : Speeds a) {r : ℝ} (hr : 0 ≤ r) :
    T X a r ≤ 1 := by
  have h i := mul_nonneg (ha.1 i).le hr
  exact (Finset.sum_le_sum fun i _ => sub_le_self _ (mul_nonneg (h i)
    (pi_mem hX i _).1)).trans ((border hX (fun i => a i*r) h).trans
      (sub_le_self _ (Finset.prod_nonneg fun _ _ => le_max_right _ _)))

end Sharp.FO.Arrival
