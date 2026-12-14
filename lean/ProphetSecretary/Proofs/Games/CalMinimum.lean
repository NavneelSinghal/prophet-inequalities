module

public import ProphetSecretary.Proofs.Games.CalPrior
public import ProphetSecretary.Proofs.Games.CalLabelInsert
public import ProphetSecretary.Proofs.Games.ProphetStream

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game
variable {G : Game} {B x : ℝ} {j : ℕ} {μ : Law}

theorem right_nonneg {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a (Ici x) x)
    (hu : ∀ᶠ t in 𝓝[>] x, f x ≤ f t) : 0 ≤ a := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [hu,self_mem_nhdsWithin] with t ht hxt
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_lt hxt))

theorem left_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a (Iic x) x)
    (hu : ∀ᶠ t in 𝓝[<] x, f x ≤ f t) : a ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Iic_sdiff_right] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [hu,self_mem_nhdsWithin] with t ht htx
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr (le_of_lt htx))

def Optimal (G : Game) : Prop :=
  G.Extremal ∧ (∀ H : Game, H.Enlarged → c * H.P ≤ H.V) ∧
  variation G Game.V G.A ∧ variation G Game.P G.excess

theorem derivative_nonneg (h : Optimal G) {F : ℝ → Game} {a b : ℝ}
    (h0 : F 0 = G) (hf : ∀ ε ∈ Ioc (0:ℝ) 1, (F ε).Enlarged)
    (hv : HasDerivWithinAt (fun ε => (F ε).V) a (Ici 0) 0)
    (hp : HasDerivWithinAt (fun ε => (F ε).P) b (Ici 0) 0) : 0 ≤ a - c*b := by
  refine right_nonneg (hv.fun_sub (hp.const_mul c)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε he
  simp only [h0,h.1.2.2,sub_self]
  exact sub_nonneg.mpr (h.2.1 _ (hf ε he))

theorem gap_cont (h : G.Extremal) (j : ℕ) : Continuous (G.gap j) := by
  obtain ⟨B,hb⟩ := h.1.1
  have ha : Continuous (G.A j) := continuous_iff_continuousAt.mpr fun x =>
    (A_deriv hb h.1.2.1 h.2.1 j x).continuousAt
  exact ha.sub (continuous_const.mul (excess_continuous hb j))

theorem gap_zero (h : G.Extremal) (j : ℕ) : G.gap j 0 = 0 := by
  obtain ⟨B,hb⟩ := h.1.1
  simp [gap,excess_zero,(A_zero hb h.1.2.1 j).1]

theorem int_bdd {f : ℝ → ℝ} [IsFiniteMeasure μ] (hc : Continuous f)
    (h : ∀ᵐ x ∂μ, x ∈ Icc 0 B) : Integrable f μ := by
  obtain ⟨K,hK⟩ := (show IsCompact (Icc 0 B) from isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable K (h.mono hK)

theorem gap_int (h : G.Extremal) (j : ℕ) [IsFiniteMeasure μ]
    (hm : ∀ᵐ x ∂μ, x ∈ Icc 0 B) :
    (∫ x, G.gap j x ∂μ) = (∫ x, G.A j x ∂μ) - c*(∫ x, G.excess j x ∂μ) := by
  obtain ⟨D,hd⟩ := h.1.1
  have ha : Continuous (G.A j) := continuous_iff_continuousAt.mpr fun x =>
    (A_deriv hd h.1.2.1 h.2.1 j x).continuousAt
  unfold gap
  rw [integral_sub (int_bdd ha hm) ((int_bdd (excess_continuous hd j) hm).const_mul c),
    integral_const_mul]


theorem label_min (h : Optimal G) {i : ℕ} (hi : i ∈ G.active) :
    let j := i+1
    (∀ x ≥ 0, G.minGap j ≤ G.gap j x) ∧
    (∀ x, supports (G.law i) x → G.gap j x = G.minGap j) ∧
    G.minGap j ≤ 0 ∧ (supports (G.law i) 0 → G.minGap j = 0) := by
  obtain ⟨B,hb⟩ := h.1.1.1
  obtain ⟨ho,hu⟩ := hb.2.2.1 i hi
  have := ho.1
  have hm : ∀ᵐ x ∂G.law i, x ∈ Icc 0 B := ho.2.1.and hu
  let j := i+1
  have hl (x : ℝ) (hx : 0 ≤ x) : G.minGap j ≤ G.gap j x := by
    have hc : Offer (Measure.dirac x) :=
      ⟨inferInstance, by simpa using hx,integrable_dirac (by simp)⟩
    have he : ∃ B, ∀ᵐ y ∂Measure.dirac x, y ≤ B := ⟨x,by simp⟩
    have ht := derivative_nonneg h (F:=fun ε => G.change i (mix (G.law i) (Measure.dirac x) ε))
      (by simp [Game.change,mix]) (fun ε he' => Prophet.enlarged_mix h.1.1 hi hc he ⟨he'.1.le,he'.2⟩)
      (h.2.2.1.1 i hi _ hc he) (h.2.2.2.1 i hi _ hc he)
    rw [integral_dirac,integral_dirac] at ht
    change (∫ x, G.gap (i+1) x ∂G.law i) ≤ G.A (i+1) x - c * G.excess (i+1) x
    rw [gap_int h.1 _ hm]
    linarith only [ht]
  have hae : ∀ᵐ x ∂G.law i, G.gap j x = G.minGap j := by
    have hf := int_bdd (gap_cont h.1 j) hm
    have hnn : 0 ≤ᵐ[G.law i] (fun x => G.gap j x - G.minGap j) :=
      ho.2.1.mono fun x hx => sub_nonneg.mpr (hl x hx)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hf.sub (integrable_const _))).mp
      (by rw [integral_sub hf (integrable_const _)]; simp [minGap,j,marks])
    exact hz.mono fun _ hx => sub_eq_zero.mp hx
  have hs := fun x (hx : supports (G.law i) x) => support_eq (gap_cont h.1 j) hae hx
  exact ⟨hl,hs,(hl 0 le_rfl).trans_eq (gap_zero h.1 _),fun h0 =>
    (hs _ h0).symm.trans (gap_zero h.1 _)⟩

theorem stream_nonneg (h : Optimal G) (hx : 0 ≤ x) : 0 ≤ G.gap 0 x := by
  rcases hx.eq_or_lt with he|hx
  · rw [← he,gap_zero h.1]
  have hu : ∃ B, positiveMarks (Measure.dirac x) B :=
    ⟨x,measure_lt_top _ _,by simp [hx]⟩
  have ht := derivative_nonneg h (F:=fun ε => G.addStream (ENNReal.ofReal ε • Measure.dirac x))
    (by simp [addStream]) (fun ε _ => Prophet.enlarged_add_smul h.1.1 _ hu ε)
    (h.2.2.1.2 _ hu).1 (h.2.2.2.2 _ hu).1
  simpa only [integral_dirac,gap] using ht


theorem stream_min (h : Optimal G) (hx : 0 < x) (hs : supports G.ν x) :
    G.gap 0 x = 0 := by
  obtain ⟨B,hb⟩ := h.1.1.1
  let σ := G.ν.restrict (Ioi (x/2))
  have hr : σ ≤ G.ν := Measure.restrict_le_self
  have hh : positiveMarks σ B := by
    refine ⟨?_,?_⟩
    · rw [show σ = G.ν.restrict (Ioi (x/2)) from rfl, Measure.restrict_apply_univ]
      exact (stream_le_intensity G _).trans_lt (hb.2.2.2.2.2 _ (half_pos hx))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hb.2.2.2.1]
        with y hy hB
      exact ⟨(half_pos hx).trans hy,hB.2⟩
  have : IsFiniteMeasure σ := ⟨hh.1⟩
  have hu : ∃ B, positiveMarks σ B := ⟨B,hh⟩
  have ht := derivative_nonneg h (F:=fun ε => {G with ν := G.ν - ENNReal.ofReal ε • σ})
    (by simp) (fun _ _ => Prophet.enlarged_remove h.1.1 _)
    ((h.2.2.1.2 σ hu).2 hr) ((h.2.2.2.2 σ hu).2 hr)
  have he : ∀ᵐ y ∂σ, y ∈ Icc 0 B := hh.2.mono fun _ hy => Ioc_subset_Icc_self hy
  have hn : 0 ≤ᵐ[σ] G.gap 0 := he.mono fun _ hy => stream_nonneg h hy.1
  have hz : (∫ y, G.gap 0 y ∂σ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [gap_int h.1 0 he]
    linarith only [ht]
  have hw := (integral_eq_zero_iff_of_nonneg_ae hn (int_bdd (gap_cont h.1 0) he)).mp hz
  have hm : supports σ x := by
    rw [support_iff,Measure.mem_support_iff_forall]
    intro U hU
    rw [show σ = G.ν.restrict (Ioi (x/2)) from rfl,Measure.restrict_apply' measurableSet_Ioi]
    exact (Measure.mem_support_iff_forall _).mp (support_iff.mp hs) _
      (inter_mem hU (Ioi_mem_nhds (half_lt_self hx)))
  exact support_eq (gap_cont h.1 0) hw hm


theorem match_of_optimal (h : Optimal G) (hc : 0 < c) (hj : j ∈ G.indices) : Match G j := by
  obtain ⟨B,hb⟩ := h.1.1.1
  have := sample_prob hb
  intro x hx hsup
  have hm : ∀ y ≥ 0, G.gap j x ≤ G.gap j y := by
    rcases hj with rfl|⟨i,hi,rfl⟩
    · intro y hy
      rw [stream_min h hx hsup]
      exact stream_nonneg h hy
    · intro y hy
      rw [(label_min h hi).2.1 x hsup]
      exact (label_min h hi).1 y hy
  have ha := A_deriv hb h.1.1.2.1 h.1.2.1 j x
  have he := excess_deriv hb j x
  have hu := right_nonneg (ha.hasDerivWithinAt.fun_sub (he.2.const_mul c))
    (show ∀ᶠ t in 𝓝[>] x, G.gap j x ≤ G.gap j t from by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hm t (hx.trans ht).le)
  have hl := left_nonpos (ha.hasDerivWithinAt.fun_sub (he.1.const_mul c))
    (show ∀ᶠ t in 𝓝[<] x, G.gap j x ≤ G.gap j t from by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with t ht
      exact hm t (le_of_lt ht))
  have hm' : prob G.sample (fun w => G.rivals j w < x) ≤
      prob G.sample (fun w => G.rivals j w ≤ x) :=
    measureReal_mono (fun w hw => (show G.rivals j w < x from hw).le)
  have hle := mul_le_mul_of_nonneg_left hm' hc.le
  exact ⟨le_antisymm (sub_nonpos.mp hl) (hle.trans (sub_nonneg.mp hu)),
    le_antisymm ((sub_nonpos.mp hl).trans hle) (sub_nonneg.mp hu)⟩

/-- At the origin only the right derivative is needed. A stream trial has
zero chance of being accepted at zero, ruling out an atom there for M. -/
theorem maximum_pos (h : Optimal G) (hc : 0 < c) :
    ∀ᵐ w ∂G.sample, 0 < G.M w := by
  obtain ⟨B,hb⟩ := h.1.1.1
  have := sample_prob hb
  have ha := A_deriv hb h.1.1.2.1 h.1.2.1 0 0
  have he := excess_deriv hb 0 0
  have hu := right_nonneg (ha.hasDerivWithinAt.fun_sub (he.2.const_mul c))
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), G.gap 0 0 ≤ G.gap 0 t from by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [gap_zero h.1]
      exact stream_nonneg h (le_of_lt ht))
  rw [(A_zero hb h.1.1.2.1 0).2,zero_sub,neg_nonneg] at hu
  have hz : prob G.sample (fun w => G.rivals 0 w ≤ 0) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hu hc) measureReal_nonneg
  simp only [prob,rivals,true_or,Set.sep_true] at hz
  rw [ae_iff]
  rw [measureReal_def,ENNReal.toReal_eq_zero_iff] at hz
  simpa only [M,not_lt] using hz.resolve_right (measure_ne_top _ _)

end Sharp.PS.Cal
