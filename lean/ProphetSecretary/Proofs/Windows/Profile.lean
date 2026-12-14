module

public import ProphetSecretary.Proofs.Windows.Limits

/-! Common time and individual scores of an arbitrary solution of win:dur,
including the interval integral identities for their derivatives. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile
open Percentile Length

variable {n : ℕ} {A : System n} (ha : A.base)

def clock (A : System n) (s : ℝ) := ∫ v in (0:ℝ)..s, A.S v

include ha

lemma len_ge (i : Fin n) {x : ℝ} (hx : x ∈ unit) : 0 ≤ A.length i x := by
  obtain ⟨_, hm, e, _⟩ := ha.2.2.2.1 i
  exact e.ge.trans (hm.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1)

lemma regular : Regular A := by
  obtain ⟨hn,hX,hg,hs⟩ := ha
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M := Finset.univ.sup' hn' (fun i => A.length i 1)
  have hM : Bounded A M := by
    constructor
    · intro i
      exact (continuousOn_iff_continuous_domRestrict.mp (hs.1 i).1).measurable.comp
        ((Key.meas_score A hX i).subtype_mk (h := Key.score_unit A hX i))
    · intro i u
      have h := Key.score_unit A hX i u
      exact ⟨len_ge ⟨hn,hX,hg,hs⟩ i h, ((hs.1 i).2.1.monotoneOn h ⟨zero_le_one, le_rfl⟩ h.2).trans
        (Finset.le_sup' (fun j => A.length j 1) (Finset.mem_univ i))⟩
  have hp (i : Fin n) := (hs.1 i).2.2.2.1
  refine ⟨hg, ⟨hM.meas, ?_⟩, hp, hs.2.ge⟩
  intro i u
  have h := Key.score_unit A hX i u
  have hd := (hM.bound i u).1
  refine ⟨hd, (le_div_iff₀ (sub_pos.mpr hg.2)).mpr ?_⟩
  have hlow (v : ℝ) (hv : v ∈ Icc 0 (A.length i (A.Q i u))) : 1 - A.g ≤ A.others i v := by
    rw [← hs.2]
    have hS : A.S 0 ≤ A.S v :=
      Finset.prod_le_prod₀ (fun j _ => (hp j).le) (fun j _ => hM.B_mono j hv.1)
    refine hS.trans ?_
    unfold System.S System.others
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg (fun j _ =>
      (hp j).le.trans (hM.B_mono j hv.1))) (B_le_one _ _ _)
  have he := intervalIntegral.integral_mono_on (μ := volume) hd intervalIntegrable_const
    ((hM.others_cont i).intervalIntegrable _ _) hlow
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, (hs.1 i).2.2.2.2 _ h] at he
  exact he.trans (mul_le_of_le_one_right hg.1.le h.2)

lemma S_cont : Continuous A.S :=
  continuous_finsetProd _ (fun j _ => ((regular ha).bound.B_lipschitz j).continuous)

lemma Bpos (i : Fin n) {v : ℝ} (hv : 0 ≤ v) : 0 < A.B i v :=
  ((regular ha).pos i).trans_le ((regular ha).bound.B_mono i hv)

lemma S_mono : MonotoneOn A.S (Ici 0) :=
  fun _ hx _ _ hxy => Finset.prod_le_prod₀ (fun j _ => (Bpos ha j hx).le)
    (fun j _ => (regular ha).bound.B_mono j hxy)

lemma S_bounds {s : ℝ} (hs : 0 ≤ s) : A.S s ∈ Icc (1-A.g) 1 :=
  ⟨(regular ha).lower.trans (S_mono ha le_rfl hs hs),
    Finset.prod_le_one₀ (fun j _ => (Bpos ha j hs).le) (fun j _ => B_le_one _ j s)⟩

lemma Spos {s : ℝ} (hs : 0 ≤ s) : 0 < A.S s :=
  (sub_pos.mpr (regular ha).hg.2).trans_le (S_bounds ha hs).1

lemma clock_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x)*(1-A.g) ≤ clock A y - clock A x := by
  have hi := (S_cont ha).intervalIntegrable (μ := volume)
  unfold clock
  rw [intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x)]
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hi x y)
      (fun v hv => (S_bounds ha (hx.trans hv.1)).1)

lemma clock_strict : StrictMonoOn (clock A) (Ici 0) := by
  intro x hx y _ hxy
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (regular ha).hg.2))
    (clock_lower ha hx hxy.le))

lemma time_spec {y : ℝ} (hy : y ∈ unit) :
    A.time y ∈ Icc 0 (cap A.g) ∧ clock A (A.time y) = A.g*y := by
  have hg := (regular ha).hg
  have hc : Continuous (clock A) :=
    intervalIntegral.continuous_primitive (S_cont ha).intervalIntegrable _
  have h0 : clock A 0 = 0 := by simp [clock]
  have h1 := clock_lower ha le_rfl (cap_nonneg hg)
  rw [h0, sub_zero, sub_zero, cap, div_mul_cancel₀ _ (sub_pos.mpr hg.2).ne'] at h1
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (cap_nonneg hg) hc.continuousOn
    (show A.g*y ∈ Icc (clock A 0) (clock A (cap A.g)) from
      ⟨h0.le.trans (mul_nonneg hg.1.le hy.1), (mul_le_of_le_one_right hg.1.le hy.2).trans h1⟩)
  have eq : A.time y = s := by
    apply IsLeast.csInf_eq
    exact ⟨⟨hs.1,he.ge⟩, fun t ht => ((clock_strict ha).le_iff_le hs.1 ht.1).mp
      (he.le.trans ht.2)⟩
  rw [eq]
  exact ⟨hs,he⟩

lemma time_nonneg {y : ℝ} (hy : y ∈ unit) : 0 ≤ A.time y := (time_spec ha hy).1.1

lemma time_zero : A.time 0 = 0 := by
  have h := time_spec ha (show (0:ℝ) ∈ unit from ⟨le_rfl, zero_le_one⟩)
  apply (clock_strict ha).injOn h.1.1 (show (0:ℝ) ∈ Ici 0 from le_rfl)
  simpa [clock] using h.2

lemma time_mono : MonotoneOn A.time unit := by
  intro x hx y hy hxy
  apply ((clock_strict ha).le_iff_le (time_nonneg ha hx) (time_nonneg ha hy)).mp
  rw [(time_spec ha hx).2, (time_spec ha hy).2]
  exact mul_le_mul_of_nonneg_left hxy (regular ha).hg.1.le

lemma time_cont : ContinuousOn A.time unit := by
  have hg := (regular ha).hg
  apply (LipschitzOnWith.of_le_add_mul ⟨cap A.g, cap_nonneg hg⟩ _).continuousOn
  intro x hx y hy
  change A.time x ≤ A.time y + cap A.g * dist x y
  rw [Real.dist_eq, ← sub_le_iff_le_add']
  rcases le_total (A.time x) (A.time y) with h | h
  · exact (sub_nonpos.mpr h).trans (mul_nonneg (cap_nonneg hg) (abs_nonneg _))
  have hs := clock_lower ha (time_nonneg ha hy) h
  rw [(time_spec ha hx).2, (time_spec ha hy).2, ← mul_sub] at hs
  rw [cap, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hg.2)]
  exact hs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hg.1.le)

lemma F_cont : ContinuousOn A.F unit :=
  continuousOn_const.div ((S_cont ha).comp_continuousOn (time_cont ha))
    (fun _ hx => (Spos ha (time_nonneg ha hx)).ne')

lemma F_lower {y : ℝ} (hy : y ∈ unit) : A.g ≤ A.F y :=
  (le_div_iff₀ (Spos ha (time_nonneg ha hy))).mpr
    (mul_le_of_le_one_right (regular ha).hg.1.le (S_bounds ha (time_nonneg ha hy)).2)

lemma time_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt A.time (A.F x) x := by
  have hx' := Ioo_subset_Icc_self hx
  have hc := (time_cont ha).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hS := S_cont ha
  have hf : HasDerivAt (fun s => clock A s / A.g) (A.S (A.time x) / A.g) (A.time x) :=
    (intervalIntegral.integral_hasDerivAt_right (hS.intervalIntegrable _ _)
      hS.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt).div_const _
  have hg := (regular ha).hg.1
  have h := HasDerivAt.of_local_left_inverse hc hf
    (div_pos (Spos ha (time_nonneg ha hx')) hg).ne' (by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      rw [(time_spec ha hy).2, mul_div_cancel_left₀ _ hg.ne'])
  rwa [inv_div] at h

lemma time_integral {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (∫ t in x..y, A.F t) = A.time y - A.time x := by
  have hs : Icc x y ⊆ unit := Icc_subset_Icc hx hy
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy ((time_cont ha).mono hs)
  · exact fun _ ht => time_deriv ha ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩
  · exact ((F_cont ha).mono (by rwa [uIcc_of_le hxy])).intervalIntegrable

lemma x_lower (i : Fin n) {y : ℝ} (hy : y ∈ unit) : y ≤ A.x i y := by
  have hg := (regular ha).hg.1
  apply (le_div_iff₀ hg).mpr
  rw [mul_comm, ← (time_spec ha hy).2]
  apply intervalIntegral.integral_mono_on (time_nonneg ha hy)
    ((S_cont ha).intervalIntegrable _ _) (((regular ha).bound.others_cont i).intervalIntegrable _ _)
  intro v hv
  unfold System.S System.others
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (Finset.prod_nonneg (fun j _ => (Bpos ha j hv.1).le)) (B_le_one _ _ _)

lemma x_deriv (i : Fin n) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (A.x i) (A.B i (A.time y))⁻¹ y := by
  have hc := (regular ha).bound.others_cont i
  have h : HasDerivAt (primitive A i) (A.others i (A.time y)) (A.time y) :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hh := (h.comp y (time_deriv ha hy)).div_const A.g
  have ht := time_nonneg ha (Ioo_subset_Icc_self hy)
  have he : A.S (A.time y) = A.others i (A.time y) * A.B i (A.time y) :=
    (Finset.prod_erase_mul _ (fun j => A.B j (A.time y)) (Finset.mem_univ i)).symm
  have h1 := (Bpos ha i ht).ne'
  have h2 := (regular ha).hg.1.ne'
  have h3 : A.others i (A.time y) ≠ 0 :=
    (Finset.prod_pos (fun j _ => Bpos ha j ht)).ne'
  unfold System.F at hh
  rw [he] at hh
  convert hh using 1
  · rfl
  · field_simp

lemma x_integral (i : Fin n) {y : ℝ} (hy : y ∈ unit) :
    (∫ t in (0:ℝ)..y, (A.B i (A.time t))⁻¹) = A.x i y := by
  have hs : Icc (0:ℝ) y ⊆ unit := Icc_subset_Icc le_rfl hy.2
  have h : Continuous (primitive A i) := intervalIntegral.continuous_primitive
    ((regular ha).bound.others_cont i).intervalIntegrable _
  have hx : ContinuousOn (A.x i) unit := (h.comp_continuousOn (time_cont ha)).div_const _
  have hi : ContinuousOn (fun t => (A.B i (A.time t))⁻¹) unit :=
    (((regular ha).bound.B_lipschitz i).continuous.comp_continuousOn (time_cont ha)).inv₀
      (fun t ht => (Bpos ha i (time_nonneg ha ht)).ne')
  have hz : A.x i 0 = 0 := by simp [System.x, time_zero ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 (hx.mono hs)
    (fun t ht => x_deriv ha i ⟨ht.1, ht.2.trans_le hy.2⟩)
    ((hi.mono (by rwa [uIcc_of_le hy.1])).intervalIntegrable), hz, sub_zero]

lemma duration_iff (i : Fin n) (u : ℝ) {y : ℝ} (hy : y ∈ unit) :
    A.time y < A.length i (A.Q i u) ↔ A.x i y < A.Q i u := by
  have hq := Key.score_unit A ha.2.1 i u
  rw [← ((regular ha).strict i).lt_iff_lt (time_nonneg ha hy) (len_ge ha i hq)]
  unfold primitive System.x
  rw [(ha.2.2.2.1 i).2.2.2.2 _ hq, div_lt_iff₀ (regular ha).hg.1, mul_comm A.g]

lemma duration_le (i : Fin n) (u : ℝ) : A.length i (A.Q i u) ≤ A.time 1 := by
  have h : (1:ℝ) ∈ unit := ⟨zero_le_one, le_rfl⟩
  exact le_of_not_gt fun h' => ((Key.score_unit A ha.2.1 i u).2).not_gt
    ((x_lower ha i h).trans_lt ((duration_iff ha i u h).mp h'))

end Sharp.Windows.Profile
