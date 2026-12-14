module

public import ProphetSecretary.Proofs.Games.SelectCompare
public import ProphetSecretary.Proofs.Games.SelectLower
public import ProphetSecretary.Proofs.Games.SelectVoid
public import ProphetSecretary.Proofs.Games.SelectLog
public import ProphetSecretary.Proofs.Games.CalUnique

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Select
open Game
variable {G : Game} {B x : ℝ} {j : ℕ} {μ : Law}

/-- The mass strictly above x is the supremum of the closed tails at
almost-everywhere eligible levels y > x. This includes any atom at the
lowest such level, so no separate estimate on the size of atoms is needed. -/
theorem tail_all (hx : μ (Ioi x) < ⊤) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ᵐ y ∂μ, x < y → μ.real (Ici y) ≤ K) : μ.real (Ioi x) ≤ K := by
  let S := {y | x < y ∧ μ.real (Ici y) ≤ K}
  have he : μ (Ioi x) ≤ μ S := measure_mono_ae (hu.mono fun _ hy ht => ⟨ht,hy ht⟩)
  have hl (y : ℝ) (hy : y ∈ S) : μ (Ici y) ≤ ENNReal.ofReal K := by
    have hh := (measure_mono (Ici_subset_Ioi.mpr hy.1) (μ:=μ)).trans_lt hx
    exact (ENNReal.ofReal_toReal hh.ne).ge.trans (ENNReal.ofReal_le_ofReal hy.2)
  apply ENNReal.toReal_le_of_le_ofReal hk
  apply he.trans
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS]
  have hb : BddBelow S := ⟨x,fun _ hy => hy.1.le⟩
  by_cases hm : sInf S ∈ S
  · exact (measure_mono (show S ⊆ Ici (sInf S) from fun y hy => csInf_le hb hy)).trans
      (hl _ hm)
  obtain ⟨u,hd,ht,hu⟩ := exists_seq_tendsto_sInf hS hb
  have hs : S ⊆ ⋃ n, Ici (u n) := by
    intro y hy
    have hy' := (csInf_le hb hy).lt_of_ne (by rintro rfl; exact hm hy)
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const hy').exists
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have hm' : Monotone fun n => Ici (u n) :=
    fun _ _ hab => Ici_subset_Ici.mpr (hd hab)
  refine (measure_mono hs).trans ?_
  rw [hm'.measure_iUnion]
  exact iSup_le fun n => hl _ (hu n)

theorem supported_intensity (G : Game) :
    ∀ᵐ y ∂G.intensity, ∃ j ∈ G.indices, supports (G.marks j) y := by
  rw [intensity,ae_add_measure_iff,Measure.ae_sum_iff]
  refine ⟨(Cal.support_ae G.ν).mono fun _ hy => ⟨0,mem_insert _ _,hy⟩,fun i => ?_⟩
  split
  next hi => exact ae_restrict_of_ae ((Cal.support_ae (G.law i)).mono
    fun _ hy => ⟨i+1,Or.inr ⟨i,hi,rfl⟩,hy⟩)
  next => simp

theorem count_decreasing (h : G.bounded B) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    G.count y ≤ G.count x :=
  measureReal_mono (Ioi_subset_Ioi hxy) (h.2.2.2.2.2 _ hx).ne

theorem R_pos (h : G.Extremal) (hc : 0 < 1-c) (he : G.expiryProb = 1-c)
    (x : ℝ) (hx : 0 < x) : 0 < G.R 0 x := by
  obtain ⟨B,hb⟩ := h.1.1
  refine lt_of_lt_of_le ?_ (lower h hb hc he x hx)
  have hb' := hb.1
  have hj := h.2.1
  have hn : 0 ≤ G.count ((1-c)*x/4) := measureReal_nonneg
  exact mul_pos (by positivity) (lt_min zero_lt_one (by positivity))


def cutoffRate (G : Game) (x : ℝ) :=
  (1-c)^2*x/(8*(1+G.count ((1-c)*x/4)))

theorem rate_est (h : G.CompactGame) (he : G.expiryProb = 1-c)
    (hc : 0 < 1-c) (hx : x ∈ Ioc (0:ℝ) 1) :
    0 < cutoffRate G x ∧ cutoffRate G x ≤ 1 ∧ ∀ y ≥ x, cutoffRate G x ≤ G.R 0 y := by
  let D := G.count ((1-c)*x/4)
  have hc' : 1-c ≤ 1 := sub_le_self _ h.2.2.2.2.1.1
  have hc1 : c ≤ 1 := by linarith
  have hx0 := hx.1
  have hn : 0 ≤ D := measureReal_nonneg
  have heq : cutoffRate G x = (1-c)/2*((1-c)*x/(4*(1+D))) := by
    change (1-c)^2*x/(8*(1+D)) = _
    field_simp
    ring
  have ht : (1-c)*x/(4*(1+D)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn,(mul_le_of_le_one_left hx0.le hc').trans hx.2]
  rw [heq]
  refine ⟨by positivity, (mul_le_of_le_one_right (by positivity) ht).trans (by linarith),?_⟩
  intro y hy
  have hb := h.2.2.2.2.1
  refine le_trans ?_ (lower h.1 hb hc he y (hx0.trans_le hy))
  refine mul_le_mul_of_nonneg_left (le_min ht ?_) (by positivity)
  have hd : G.count ((1-c)*y/4) ≤ D := count_decreasing hb (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy hc.le) (by norm_num))
  have hk : 0 ≤ G.count ((1-c)*y/4) := measureReal_nonneg
  have ha := mul_le_of_le_one_left hk hc1
  have hj := h.1.2.1
  have hcp := hb.1
  refine div_le_div₀ (mul_nonneg hc.le (hx0.le.trans hy))
    (mul_le_mul_of_nonneg_left hy hc.le) (by positivity) ?_
  linarith only [ha,hd,h.2.2.2.1.2,hc1]

theorem tail (h : G.CompactGame) (hcal : G.calibrated)
    (hc : 0 < 1-c) (hx : x ∈ Ioc (0:ℝ) 1) :
    G.count x ≤ 1 - log (cutoffRate G x) := by
  have he := hcal.2.2.2.2.2.1
  have hb := h.2.2.2.2.1
  obtain ⟨hl,hu,hr⟩ := rate_est h he hc hx
  refine tail_all (hb.2.2.2.2.2 x hx.1)
    (sub_nonneg.mpr ((Real.log_nonpos hl.le hu).trans zero_le_one)) ?_
  filter_upwards [supported_intensity G] with y hy hxy
  obtain ⟨j,hj,hsp⟩ := hy
  have hy0 := hx.1.trans hxy
  have hh := (hr y hxy.le).trans (R_le h.1 j hj y)
  rw [(hcal.2.2.1 j hj y hy0 hsp).1] at hh
  have hz := hh.trans ((mul_le_of_le_one_left (show 0 ≤ prob G.sample
    (fun w => G.rivals j w < y) from measureReal_nonneg) (by linarith : c ≤ 1)).trans
      (void_bound hb hj hy0))
  have ht := Real.log_le_log hl hz
  rw [Real.log_exp] at ht
  linarith


theorem measurable_count (G : Game) : Measurable G.count :=
  (show Antitone (fun x => G.intensity (Ioi x)) from
    fun _ _ hxy => measure_mono (Ioi_subset_Ioi hxy)).measurable.ennreal_toReal

theorem count_integrable (h : G.CompactGame) (hcal : G.calibrated)
    (hc : 0 < 1-c) : IntegrableOn G.count (Ioc 0 c) := by
  obtain ⟨K,d,hK,hd,hr⟩ := h.2.2.2.2.2
  have hb := h.2.2.2.2.1
  let L : ℝ := 1 - log ((1-c)^2) + log 8
  let D : ℝ := 4/(1-c)
  let a := fun x : ℝ => K*(1 + log (D/x)^2)
  have hc' : c ≤ 1 := by linarith
  have hη : 1-c ≤ 1 := sub_le_self _ hb.1
  have hn : 0 ≤ L := by
    have hh := Real.log_nonpos (sq_nonneg (1-c)) (pow_le_one₀ hc.le hη (n:=2))
    have ht := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    unfold L; linarith
  have hu (x : ℝ) (hx : x ∈ Ioc 0 c) (hxd : x < d) :
      G.count x ≤ L - log x + a x := by
    have hx0 := hx.1
    have hs : (1-c)*x/4 ∈ Ioo (0:ℝ) d :=
      ⟨by positivity,by linarith only [mul_le_of_le_one_left hx0.le hη,hxd,hx0]⟩
    have ht := tail h hcal hc (show x ∈ Ioc (0:ℝ) 1 from ⟨hx0,hx.2.trans hc'⟩)
    have he := hr _ hs
    have hnn : 0 ≤ G.count ((1-c)*x/4) := measureReal_nonneg
    have heq : 1 / ((1-c)*x/4) = D/x := by unfold D; field_simp
    rw [heq] at he
    rw [cutoffRate,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hx0.ne',Real.log_mul (by norm_num) (by positivity)] at ht
    unfold L a
    linarith only [ht,he]
  have hconst : Integrable (fun _ : ℝ => G.count d + L) (volume.restrict (Ioc 0 c)) :=
    integrable_const _
  have hsq : Integrable a (volume.restrict (Ioc 0 c)) :=
    ((integrable_const (1:ℝ)).add (log_integrable D c)).const_mul K
  refine ((hconst.sub (log_simple c)).add hsq).mono'
    (measurable_count G).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' : x ∈ Ioc 0 c := hx
  have hzero : 0 ≤ G.count x := measureReal_nonneg
  simp only [Real.norm_eq_abs,abs_of_nonneg hzero,Pi.add_apply,Pi.sub_apply]
  by_cases hxd : x < d
  · have ht : 0 ≤ G.count d := measureReal_nonneg
    linarith only [hu x hx' hxd,ht]
  · have ha : 0 ≤ a x := by unfold a; positivity
    linarith only [ha,hn,Real.log_nonpos hx'.1.le (hx'.2.trans hc'),
      count_decreasing hb hd (le_of_not_gt hxd)]

end Sharp.PS.Select
