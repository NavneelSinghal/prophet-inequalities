module

public import ProphetSecretary.Proofs.IID.Bellman

/-! A rank policy sees the rank even on a flat part of the amount
function. Insert a rank, keeping it unchanged in the policy history.
Only the payment and the Bellman cost use its amount. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked.RankValue
open Game Cloud

variable {I : Ranked} {r : Policy} {C : ℝ → ℝ} {a t u : ℝ}

def reward (I : Ranked) (e : Event) :=
  if e = expiry then 0 else if source e = 1 then I.d else I.x (amount e)

def bonus (I : Ranked) (C : ℝ → ℝ) (e : Event) :=
  if source e = 0 ∧ e ≠ expiry then pos (I.x (amount e) - C e.1) else 0

def pick (I : Ranked) (r : Policy) (t u : ℝ) (b : Batch) :=
  stop r u (I.scene true t b)

theorem pick_meas (hr : I.legal r) (t u : ℝ) : Measurable (pick I r t u) :=
  hr.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem sound (I : Ranked) (t : ℝ) : ∀ᵐ b ∂batchLaw I.ranks, Sound b t := by
  have ht : ∀ᵐ z ∂uniform, z ∈ Ioo (0:ℝ) 1 ∧ z ≠ t := by
    refine Eventually.and ?_ (ae_restrict_of_ae (volume.ae_ne t))
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [batch_time_injective I.ranks,batch_time_ae I.ranks ht] with b hb hi
  constructor
  · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩ _ ⟨_,⟨j,_,rfl⟩,rfl⟩ he
    rw [hb he]
  · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
    exact hi i

theorem duration {b : Batch} (hb : Sound b t) (ht : t ∈ Ioo (0:ℝ) 1) :
    elapsed (pick I r t u b) ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
  rcases (scene_stop_cases (I:=I) (r:=r) (q:=true) (u:=u) hb ht rfl).1 with h|⟨_,h⟩|h
  · unfold pick
    rw [h]; norm_num [expiry]
  · unfold pick
    rw [h]; exact ht.1.le
  · exact h.2.1.1.le

private def extra (I : Ranked) (C : ℝ → ℝ) (p : Point) := pos (I.x p.2 - C p.1)

private theorem extra_meas (I : Ranked) (hc : Measurable C) : Measurable (extra I C) :=
  ((I.measurable.comp measurable_snd).sub (hc.comp measurable_fst)).max measurable_const

private theorem available (I : Ranked) (hc : Measurable C)
    (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z) (ha : a ∈ Icc (0:ℝ) 1) :
    (∫⁻ p : Point, if p.1 ≤ a then ENNReal.ofReal (extra I C p) else 0 ∂uniform.prod I.ranks) =
      ENNReal.ofReal (I.cost 1 C a) := by
  let f (p : Point) := if p.1 ≤ a then extra I C p else 0
  have hm : Measurable f :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) (extra_meas I hc)
      measurable_const
  have hnn : ∀ p, 0 ≤ f p := by
    intro p
    unfold f
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hi : Integrable f (uniform.prod I.ranks) := by
    refine (((show Integrable I.x I.ranks from I.finite).abs.comp_snd uniform)).mono'
      hm.aestronglyMeasurable ?_
    have ht : ∀ᵐ z ∂uniform, z ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with p hp
    rw [norm_of_nonneg (hnn p)]
    unfold f
    split
    · exact max_le ((sub_le_self _ (hn _ hp)).trans (le_abs_self _)) (abs_nonneg _)
    · exact abs_nonneg _
  have he : (∫ p, f p ∂uniform.prod I.ranks) = I.cost 1 C a := by
    rw [integral_prod _ hi,cost,intervalIntegral.integral_of_le ha.1]
    have hr : uniform.restrict (Iic a) = volume.restrict (Ioc 0 a) := by
      rw [uniform,Measure.restrict_restrict measurableSet_Iic,inter_comm,
        Ioc_inter_Iic,min_eq_right ha.2]
    rw [← hr,← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ≤ a
    · rw [indicator_of_mem (show z ∈ Iic a from hz),μ,ENNReal.ofReal_one,one_smul,ν,
        integral_map I.measurable.aemeasurable
          (show AEStronglyMeasurable (fun y : ℝ => pos (y-C z)) I.ν from
            ((continuous_id'.sub continuous_const).sup continuous_const).aestronglyMeasurable)]
      simp only [f,hz,ite_true,extra]
    · simp [f,hz]
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnn)]
  exact lintegral_congr fun p => by simp [f,apply_ite ENNReal.ofReal]

private theorem bonus_lint (hr : I.legal r) (ht : t ∈ Ioo (0:ℝ) 1) (u : ℝ)
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z) :
    (∫⁻ b, ENNReal.ofReal (bonus I C (pick I r t u b)) ∂batchLaw I.ranks) ≤
      ∫⁻ b, ENNReal.ofReal (I.cost 1 C (elapsed (pick I r t u b))) ∂batchLaw I.ranks := by
  let F (P : Set Point) (p : Point) :=
    if I.select r t u P = ordinary p then ENNReal.ofReal (extra I C p) else 0
  have hf : Measurable (fun z : Batch × Point => F (cloud z.1) z.2) :=
    Measurable.ite (measurableSet_eq_fun ((pick_meas hr t u).comp measurable_fst)
      (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd)))
      ((extra_meas I hc).comp measurable_snd).ennreal_ofReal measurable_const
  have hi : Measurable (fun z : Batch × Point => F (insert z.2 (cloud z.1)) z.2) :=
    Measurable.ite ((measurable_hit hr).preimage
      ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
      ((extra_meas I hc).comp measurable_snd).ennreal_ofReal measurable_const
  have hm := Cloud.mecke I.ranks F hf hi
  rw [lintegral_lintegral_swap (f:=fun p b => F (insert p (cloud b)) p)
    (hi.comp measurable_swap).aemeasurable] at hm
  refine le_trans ?_ (hm.le.trans ?_)
  · refine lintegral_mono fun b => ?_
    unfold bonus
    split
    next h =>
      rcases scene_mem (stop_mem h.2) with he|⟨i,hi,he⟩
      · change pick I r t u b = _ at he
        simp [he,source] at h
      · refine le_trans ?_ (Finset.single_le_sum (f:=fun j => F (cloud b) (b.2 j))
          (fun _ _ => zero_le) (Finset.mem_range.mpr hi))
        change pick I r t u b = _ at he
        unfold F
        rw [ite_eq_left (show I.select r t u (cloud b) = _ from he),he]
        exact le_rfl
    next => simp
  · apply lintegral_mono_ae
    filter_upwards [sound I t] with b hb
    rw [← available I hc hn (duration hb ht)]
    apply lintegral_mono_ae
    have hu : ∀ᵐ z ∂uniform, z ≤ 1 ∧ ∀ e ∈ I.scene true t b, e.1 ≠ z := by
      have : NullSingletonClass uniform := by unfold uniform; infer_instance
      have h₁ : ∀ᵐ z ∂uniform, z ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
      filter_upwards [h₁,uniform.ae_ne t,ae_all_iff.mpr (fun i => uniform.ae_ne (b.2 i).1)]
        with z hz ht hi
      refine ⟨hz.2,?_⟩
      intro e he
      rcases scene_mem he with rfl|⟨i,_,rfl⟩
      · exact ht.symm
      · exact (hi i).symm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with p hp
    unfold F
    split
    next h =>
      have he := (inserted_iff (r:=r) (u:=u) (e:=ordinary p) (scene_finite I true t b)
        (hb.inj I true) hp.1 hp.2)
      have hh : stop r u (insert (ordinary p) (I.scene true t b)) = ordinary p := by
        rw [← Mecke.context_insert]
        exact h
      rw [ite_eq_left (show p.1 ≤ elapsed (pick I r t u b) from (he.mp hh).1)]
    next => exact zero_le

theorem stream (hr : I.legal r) (ht : t ∈ Ioo (0:ℝ) 1) (u : ℝ)
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z)
    (hi : Integrable (fun b => I.cost 1 C (elapsed (pick I r t u b))) (batchLaw I.ranks)) :
    Integrable (fun b => bonus I C (pick I r t u b)) (batchLaw I.ranks) ∧
    (∫ b, bonus I C (pick I r t u b) ∂batchLaw I.ranks) ≤
      ∫ b, I.cost 1 C (elapsed (pick I r t u b)) ∂batchLaw I.ranks := by
  have hx : ∀ᵐ b ∂batchLaw I.ranks, 0 ≤ I.cost 1 C (elapsed (pick I r t u b)) := by
    filter_upwards [sound I t] with b hb
    exact intervalIntegral.integral_nonneg (duration hb ht).1
      (fun _ _ => integral_nonneg (fun _ => le_max_right _ _))
  have hl := bonus_lint hr ht u hc hn
  rw [← ofReal_integral_eq_lintegral_ofReal hi hx] at hl
  have hg : ∀ᵐ b ∂batchLaw I.ranks, 0 ≤ bonus I C (pick I r t u b) := by
    filter_upwards with b
    unfold bonus
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hm : Measurable (bonus I C) :=
    Measurable.ite ((measurableSet_eq_fun measurable_snd.fst measurable_const).inter
      (measurableSet_eq_fun measurable_id measurable_const).compl) (extra_meas I hc |>.comp
        measurable_point) measurable_const
  have hbg : Integrable (fun b => bonus I C (pick I r t u b)) (batchLaw I.ranks) :=
    ⟨(hm.comp (pick_meas hr t u)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hg).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hbg hg,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hx)] at hl
  exact ⟨hbg,hl⟩

end Sharp.IID.Ranked.RankValue
