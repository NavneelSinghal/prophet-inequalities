module

public import ProphetSecretary.Trials
public import ProphetSecretary.Proofs.Games.TrialMeas
public import ProphetSecretary.Proofs.Games.CutMaximum
public import ProphetSecretary.Proofs.Games.Pending
public import ProphetSecretary.Proofs.Finite.Half
public import ProphetSecretary.Proofs.IID.Reduction

/-! Extend restoration from finitely many labels to an arbitrary countable
family. The projection preserves clocks and keeps the entire stream.
Each retained trial faces a smaller set of pending labels. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Game


namespace RestoreLimit
variable {G F : Game} {σ : ℕ → Law} {B : ℝ} {μ : Law}

private def front (G : Game) (n : ℕ) : Game :=
  {G with active := G.active ∩ Iio n}

private theorem front_unit (h : G.finiteUnit) (n : ℕ) : (front G n).finiteUnit := by
  obtain ⟨B,hb⟩ := h.1.1
  have ha : G.active ∩ Iio n ⊆ G.active := inter_subset_left
  exact ⟨⟨⟨B,bounded_active_subset hb ha⟩,h.1.2⟩,h.2.1,
    (G.intensity_active_subset ha _).trans_lt h.2.2⟩

private theorem front_restores (h : G.restores F σ) (n : ℕ) :
    (front G n).restores (front F n) σ := by
  refine ⟨front_unit h.1 n,front_unit h.2.1 n,by simp [front,h.2.2.1],h.2.2.2.1,
    fun j hj => h.2.2.2.2.1 j ?_,fun i hi => h.2.2.2.2.2 i hi.1⟩
  exact insert_subset_insert (image_mono inter_subset_left) hj

private def extra (G : Game) (j : ℕ) (z : ℝ × ℝ × Sample) :=
  pos (z.1 - G.W j (max 0 (min 1 z.2.1)) z.2.2)

private def term (G : Game) (σ : ℕ → Law) (j : ℕ) :=
  ∫ x, (∫ t in (0:ℝ)..1, ∫ w, pos (x - G.W j t w) ∂G.sample) ∂σ j

private theorem term_nonneg (G : Game) (σ : ℕ → Law) (j : ℕ) : 0 ≤ term G σ j := by
  simp only [term,intervalIntegral.integral_of_le zero_le_one]
  exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => le_max_right _ _

private theorem extra_meas (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) :
    Measurable (extra G j) :=
  (measurable_fst.sub ((measurable_W h hb j).comp
    (measurable_snd.snd.prodMk measurable_snd.fst))).max measurable_const

private theorem extra_int (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ)
    (hi : Integrable id μ) :
    Integrable (extra G j) (μ.prod (uniform.prod G.sample)) := by
  have := sample_prob h
  refine (hi.comp_fst _).mono (extra_meas h hb j).aestronglyMeasurable ?_
  filter_upwards with z
  have hn := W_nonneg h hb j z.2.2 (t := max 0 (min 1 z.2.1))
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  rw [extra,pos,norm_eq_abs,abs_of_nonneg (le_max_right _ _),id_eq,norm_eq_abs]
  exact max_le ((sub_le_self _ hn).trans (le_abs_self _)) (abs_nonneg _)

private theorem term_eq (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ)
    [IsFiniteMeasure (σ j)] (hi : Integrable id (σ j)) :
    term G σ j = ∫ z, extra G j z ∂(σ j).prod (uniform.prod G.sample) := by
  have := sample_prob h
  have hI := extra_int h hb j hi
  rw [term,integral_prod _ hI]
  refine integral_congr_ae ?_
  filter_upwards [hI.prod_right_ae] with x hx
  rw [integral_prod _ hx,intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [extra,G.W_clamp j _ (Ioc_subset_Icc_self ht)]

private theorem W_front (h : F.bounded B) (n j : ℕ) (w : Sample) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    (front F n).W j t (Pending.project (F.active ∩ Iio n) w) ≤ F.W j t w := by
  let S := ((front F n).without j).pending (Pending.project (F.active ∩ Iio n) w) t
  have hs : S ⊆ (F.without j).pending w t :=
    fun _ hi => ⟨⟨hi.1.1.1,hi.1.2⟩,hi.2⟩
  have he : (front F n).active ∩ S = F.active ∩ S :=
    (inter_eq_right.mpr (show S ⊆ (front F n).active from fun _ hi => hi.1.1)).trans
      (inter_eq_right.mpr (show S ⊆ F.active from fun _ hi => hi.1.1.1)).symm
  have hw : (front F n).v S (1-t) = F.v S (1-t) := by
    rw [v,v,Game.subset,Game.subset,he]
    rfl
  exact hw.le.trans (v_mono h ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ hs)

theorem sigma_int (h : G.restores F σ) {j : ℕ} (hj : j ∈ F.indices) :
    IsFiniteMeasure (σ j) ∧ Integrable id (σ j) := by
  have ha : G.active = F.active := h.2.2.1.symm
  have hj' : j ∈ G.indices := by simpa only [indices,ha] using hj
  have hu := h.2.2.2.2.1 j hj'
  have hf : IsFiniteMeasure (σ j) := ⟨hu.1⟩
  obtain ⟨B,hb⟩ := h.2.1.1.1
  refine ⟨hf,?_⟩
  cases j with
  | zero =>
    have hv := hb.2.2.2.1
    rw [h.2.2.2.1] at hv
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
    filter_upwards [(ae_add_measure_iff.mp hv).2] with x hx
    simpa only [id_eq,norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  | succ i =>
    have hi : i ∈ F.active := by simpa [indices] using hj
    suffices Integrable id (G.law i + σ (i+1)) from (integrable_add_measure.mp this).2
    rw [h.2.2.2.2.2 i (ha.symm ▸ hi)]
    exact (hb.2.2.1 i hi).1.2.2.add_measure
      ((integrable_dirac (f:=id) (by simp)).smul_measure hu.1.ne)

private theorem term_le (h : G.restores F σ) (n : ℕ) {j : ℕ} (hj : j ∈ F.indices) :
    term F σ j ≤ term (front F n) σ j := by
  obtain ⟨B,hb⟩ := h.2.1.1.1
  have hz := h.2.1.1.2.1
  obtain ⟨hf,hi⟩ := sigma_int h hj
  have ht : (front F n).bounded B := bounded_active_subset hb inter_subset_left
  have := sample_prob hb
  have hp : MeasurePreserving (Pending.project (F.active ∩ Iio n)) F.sample (front F n).sample :=
    Pending.project_map hb inter_subset_left
  have mp := (MeasurePreserving.id (σ j)).prod ((MeasurePreserving.id uniform).prod hp)
  rw [term_eq hb hz j hi,term_eq ht hz j hi,← integral_pull mp (extra_meas ht hz j)]
  apply integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((mp.integrable_comp (extra_meas ht hz j).aestronglyMeasurable).mpr (extra_int ht hz j hi))
  exact .of_forall fun z => max_le_max (sub_le_sub_left (W_front hb n j z.2.2
    (t:=max 0 (min 1 z.2.1)) ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩) _) le_rfl

private theorem mean_limit (h : G.bounded B) :
    Tendsto (fun n => ∫ w, (front G n).M w ∂(front G n).sample)
      atTop (𝓝 (∫ w, G.M w ∂G.sample)) := by
  let p n := Pending.project (G.active ∩ Iio n)
  have hp (n) : MeasurePreserving (p n) G.sample (front G n).sample :=
    Pending.project_map h inter_subset_left
  have he (n) (w) : (front G n).events (p n w) =
      {e ∈ G.events w | Pending.keep (G.active ∩ Iio n) e} :=
    (Pending.events_project inter_subset_left w).symm
  have hM {w} (hw : ∀ e ∈ G.events w, amount e ≤ B) (n) :
      (front G n).M (p n w) ≤ G.M w := by
    refine M_le_of_forall (M_nonneg G w) fun e he' => ?_
    rw [he] at he'
    exact Cut.mem_event_le hw h.1 he'.1
  have hlim : ∀ᵐ w ∂G.sample, Tendsto (fun n => (front G n).M (p n w))
      atTop (𝓝 (G.M w)) := by
    filter_upwards [amounts_bounded h] with w hw
    refine tendsto_order.mpr ⟨?_,fun _ hy => .of_forall fun n => (hM hw n).trans_lt hy⟩
    intro y hy
    by_cases hn : y < 0
    · exact .of_forall fun _ => hn.trans_le (M_nonneg _ _)
    obtain ⟨e,he',hy'⟩ : ∃ e ∈ G.events w, y < amount e := by
      by_contra! hle
      exact hy.not_ge (M_le_of_forall (not_lt.mp hn) hle)
    filter_upwards [eventually_gt_atTop (source e)] with n hn'
    refine hy'.trans_le (Cut.mem_event_le (B:=B) ?_ h.1 ?_)
    · rw [he]
      exact fun _ ha => hw _ ha.1
    · rw [he]
      refine ⟨he',?_⟩
      rcases he' with ⟨i,hi,rfl⟩|⟨a,_,rfl⟩
      · exact Or.inr ⟨hi,lt_trans (Nat.lt_succ_self i) hn'⟩
      · exact Or.inl rfl
  simp_rw [← integral_pull (hp _) (front G _).measurable_M]
  refine tendsto_integral_of_dominated_convergence G.M
    (fun n => ((front G n).measurable_M.comp (hp n).measurable).aestronglyMeasurable)
    (integrable_M h) ?_ hlim
  intro n
  filter_upwards [amounts_bounded h] with w hw
  rw [norm_eq_abs,abs_of_nonneg (M_nonneg _ _)]
  exact hM hw n

private theorem partial_le (h : G.restores F σ) (s : Finset F.indices) :
    ∀ᶠ n in atTop, ∑ j ∈ s, term F σ j.val ≤ (front F n).Tadd σ := by
  have hs : ∀ᶠ n in atTop, ∀ j ∈ s, j.val ∈ (front F n).indices := by
    refine (s.eventually_all).mpr fun j _ => ?_
    filter_upwards [eventually_gt_atTop j.val] with n hn
    rcases j.property with h0|⟨i,hi,he⟩
    · exact Or.inl h0
    · rw [← he] at hn
      exact Or.inr ⟨i,⟨hi,lt_trans (Nat.lt_succ_self i) hn⟩,he⟩
  filter_upwards [hs] with n hn
  have hf : (front F n).indices.Finite :=
    (((finite_Iio n).subset inter_subset_right).image Nat.succ).insert 0
  have := hf.fintype
  let f (j : s) : (front F n).indices := ⟨j.val.val,hn j.val j.property⟩
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun j : (front F n).indices => j.val) he))
  change (∑ j ∈ s, term F σ j.val) ≤ ∑' j : (front F n).indices, term (front F n) σ j.val
  rw [← Finset.tsum_subtype]
  exact Summable.tsum_le_tsum_of_inj f hi (fun _ _ => term_nonneg _ _ _)
    (fun j => term_le h n j.val.property) (hasSum_fintype _).summable (hasSum_fintype _).summable

end RestoreLimit

open RestoreLimit in
theorem restore_of_finite
    (hfin : ∀ (G F : Game) (σ : ℕ → Law), G.restores F σ → G.active.Finite →
      c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*F.Tadd σ ≤ F.V)
    (G F : Game) (σ : ℕ → Law) (h : G.restores F σ) :
    c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*F.Tadd σ ≤ F.V := by
  obtain ⟨B,hb⟩ := h.1.1.1
  obtain ⟨D,hd⟩ := h.2.1.1.1
  have hc : 0 ≤ 1 - c := sub_nonneg.mpr
    ((Finite.c_le_cn 1).trans (IID.Finite.cn_le_one 1 le_rfl))
  let a (j : F.indices) := term F σ j.val
  have hs (s : Finset F.indices) :
      c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*(∑ j ∈ s, a j) ≤ F.V := by
    apply le_of_tendsto ((((mean_limit hb).const_add 1).const_mul c).add_const _)
    filter_upwards [partial_le h s] with n hn
    have hu := hfin _ _ _ (front_restores h n) ((finite_Iio n).subset inter_subset_right)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hc)).trans
      (hu.trans (V_active_mono hd inter_subset_left))
  change c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*(∑' j, a j) ≤ F.V
  rcases hc.eq_or_lt with hc|hc
  · simpa only [← hc,zero_mul] using hs ∅
  have ha : Summable a := by
    refine summable_of_sum_le (c := (F.V - c * (1 + ∫ ω, G.M ω ∂G.sample)) / (1-c))
      (fun j => term_nonneg _ _ _) fun s => ?_
    exact (le_div_iff₀' hc).mpr (le_sub_iff_add_le'.mpr (hs s))
  exact le_of_tendsto ((ha.hasSum.const_mul (1-c)).const_add _) (.of_forall hs)

end Sharp.PS.Trial
