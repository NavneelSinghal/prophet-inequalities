module

public import ProphetSecretary.Proofs.Fixed.CopyTerminal
public import ProphetSecretary.Proofs.Fixed.InformationPath
public import ProphetSecretary.Proofs.Fixed.LossAverage
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Copy
open Loss Game Gain.Info

attribute [local instance] Loss.uniform_prob

variable {F : Reduction} {z t u : ℝ} {i : ℕ} {S : Set ℕ} {w : Sample}

/-! Condition on the distinguished clock. A label wins if it qualifies before
the horizon and every other ordinary label has survived until its clock. -/

private def level (F : Reduction) (z t : ℝ) := F.d + F.G * W F (z,t)

private theorem level_meas (hr : Regular F) (z : ℝ) : Measurable (level F z) :=
  measurable_const.add (measurable_const.mul
    ((W_meas hr).comp (measurable_const.prodMk measurable_id)))

private def hit (F : Reduction) (z t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < t ∧ level F z p.1 < p.2}

private def safe (F : Reduction) (S : Set ℕ) (z t : ℝ) : Set Sample :=
  {w | ∀ i ∈ S, w.1 i ∉ hit F z t}

private theorem hit_meas (hr : Regular F) (z t : ℝ) : MeasurableSet (hit F z t) :=
  (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt ((level_meas hr z).comp measurable_fst) measurable_snd)

private theorem safe_meas (hr : Regular F) (S : Set ℕ) (z : ℝ)
    {f : Sample → ℝ} (hf : Measurable f) :
    MeasurableSet {w | w ∈ safe F S z (f w)} := by
  change MeasurableSet {w | ∀ i ∈ S, w.1 i ∉ hit F z (f w)}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i : ℕ => MeasurableSet.iInter fun _ : i ∈ S => ?_
  have hi : Measurable (fun w : Sample => w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact ((measurableSet_lt hi.fst hf).inter
    (measurableSet_lt ((level_meas hr z).comp hi.fst) hi.snd)).compl

private theorem hit_prob (h : F.base) (hr : Regular F) (hi : i ∈ F.labels)
    (z : ℝ) (ht : t ∈ Icc 0 1) :
    (F.E.G.clocks i).real (hit F z t) = F.qualifies i z t := by
  have := Loss.prob h hi
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have hm := hit_meas hr z t
  rw [Game.clocks,ite_eq_left (show i ∈ F.E.G.active from hi.1),← integral_indicator_one hm,
    integral_prod ((hit F z t).indicator 1) ((integrable_const (1:ℝ)).indicator hm),
    ← qual_eq ht,qual]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ s ∂uniform, s ≠ t by simp [ae_iff]] with s hs
  by_cases hst : s < t
  · have he : (fun y => (hit F z t).indicator (1 : ℝ × ℝ → ℝ) (s,y)) =
        (Ioi (level F z s)).indicator (1 : ℝ → ℝ) := by
      funext y
      simp [indicator,hit,hst]
    rw [he,integral_indicator_one measurableSet_Ioi,ite_eq_left hst.le]
    rfl
  simp [indicator,hit,hst,show ¬ s ≤ t from fun hh => hst (hh.lt_of_ne hs)]

private theorem safe_prob (h : F.base) (hr : Regular F) (hs : S ⊆ F.labels)
    (z : ℝ) (ht : t ∈ Icc 0 1) : F.E.G.sample.real (safe F S z t) = F.survive S z t := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := clocks_prob hB
  let A := ((finite_labels h).subset hs).toFinset
  have ha : (A : Set ℕ) = S := Set.Finite.coe_toFinset _
  have hm := hit_meas hr z t
  rw [← ha,survive_prod,measureReal_def]
  change (F.E.G.sample {w | ∀ i ∈ A, w.1 i ∈ (hit F z t)ᶜ}).toReal = _
  rw [cube hB A (fun _ => (hit F z t)ᶜ) (fun _ _ => hm.compl),ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hl := hs (ha ▸ show i ∈ (A : Set ℕ) from hi)
  rw [← measureReal_def,measureReal_compl hm,probReal_univ,hit_prob h hr hl z ht]


private def wins (F : Reduction) (z : ℝ) (i : ℕ) : Set Sample :=
  {w | w.1 i ∈ hit F z (F.plan.stop z) ∧ w ∈ safe F (F.labels \ {i}) z (w.1 i).1}

private def won (F : Reduction) (z : ℝ) (i : ℕ) : Sample → ℝ :=
  (wins F z i).indicator (fun w => (w.1 i).1 + (w.1 i).2)

private theorem wins_meas (hr : Regular F) (z : ℝ) (i : ℕ) :
    MeasurableSet (wins F z i) := by
  have hi : Measurable (fun w : Sample => w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact ((hit_meas hr z _).preimage hi).inter (safe_meas hr _ _ hi.fst)

private theorem won_meas (hr : Regular F) (z : ℝ) (i : ℕ) :
    Measurable (won F z i) := by
  have hi : Measurable (fun w : Sample => w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact (hi.fst.add hi.snd).indicator (wins_meas hr z i)

private theorem won_int (h : F.base) (hr : Regular F) (z : ℝ) (hi : i ∈ F.labels) :
    Integrable (won F z i) F.E.G.sample := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := Loss.prob h hi
  have := sample_prob hB
  have hτ := measurePreserving_fst.comp (label_marginal hB i hi.1)
  have ht : Integrable id uniform := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    exact Loss.uniform_mem.mono fun _ ht => Loss.norm_le ht
  exact ((hτ.integrable_comp_of_integrable ht).add
    ((mark_marginal hB i hi.1).integrable_comp_of_integrable
      (hB.2.2.1 i hi.1).1.2.2)).indicator (wins_meas hr z i)

private def part (F : Reduction) (z : ℝ) (i : ℕ) (t : ℝ) :=
  F.survive (F.labels \ {i}) z t * ∫ y in Ioi (F.threshold z t), t + y ∂F.E.G.law i

private theorem refresh_mean (h : F.base) (hr : Regular F) (i : ℕ) (z : ℝ)
    (ht : t ∈ Icc 0 1) (y : ℝ) :
    (∫ w, won F z i (refresh i (t,y) w) ∂F.E.G.sample) =
      if t < F.plan.stop z ∧ F.threshold z t < y then
        F.survive (F.labels \ {i}) z t * (t + y) else 0 := by
  let S := F.labels \ {i}
  have hw (w : Sample) : refresh i (t,y) w ∈ wins F z i ↔
      (t < F.plan.stop z ∧ F.threshold z t < y) ∧ w ∈ safe F S z t := by
    simp only [wins,refresh,Function.update_self,mem_ofPred_eq]
    refine and_congr ?_ ?_
    · simp [hit,level,W_eq ht,Reduction.threshold]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp only [Function.update_of_ne (show j ≠ i from hj.2)]
  split
  next hty =>
    have hm : MeasurableSet (safe F S z t) := safe_meas hr S z (measurable_const (a := t))
    rw [← safe_prob h hr (show S ⊆ F.labels from sdiff_subset) z ht,
      ← smul_eq_mul,← integral_indicator_const _ hm]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      simp only [won,indicator,hw,hty,true_and]
      simp [refresh]
  next hty =>
    rw [← integral_zero Sample (G := ℝ) (μ := F.E.G.sample)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by simp [won,indicator,hw,hty]


private theorem won_mean (h : F.base) (hr : Regular F) (hi : i ∈ F.labels)
    (hz : z ∈ Icc 0 1) :
    (∫ w, won F z i w ∂F.E.G.sample) = (∫ t in (0:ℝ)..F.plan.stop z, part F z i t) ∧
    IntervalIntegrable (part F z i) volume 0 (F.plan.stop z) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := Loss.prob h hi
  have := sample_prob hB
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  let f (p : ℝ × ℝ) := ∫ w, won F z i (refresh i p w) ∂F.E.G.sample
  let g (t : ℝ) := ∫ y, f (t,y) ∂F.E.G.law i
  have hmp := refresh_map hB i
  rw [clocks,ite_eq_left (show i ∈ F.E.G.active from hi.1)] at hmp
  have hh := hmp.integrable_comp_of_integrable (won_int h hr z hi)
  have hf : Integrable f (uniform.prod (F.E.G.law i)) := hh.integral_prod_left
  have he : g =ᵐ[uniform] (Iic (F.plan.stop z)).indicator (part F z i) := by
    filter_upwards [Loss.uniform_mem,show ∀ᵐ s ∂uniform, s ≠ F.plan.stop z by simp [ae_iff]]
      with s hs hne
    unfold g f
    by_cases hst : s < F.plan.stop z
    · rw [indicator_of_mem (show s ∈ Iic (F.plan.stop z) from hst.le),part,
        ← integral_indicator measurableSet_Ioi,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp [refresh_mean h hr i z hs,hst,indicator,mul_ite])
    · rw [indicator_of_notMem (show s ∉ Iic (F.plan.stop z) from
        fun hh => hst (lt_of_le_of_ne hh hne)),← integral_zero ℝ (G := ℝ) (μ := F.E.G.law i)]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp [refresh_mean h hr i z hs,hst])
  have ht := stop_mem F.plan hz
  constructor
  · simp only [Function.comp_def] at hh
    rw [← integral_pull hmp (won_meas hr z i),integral_prod _ hh]
    change (∫ p, f p ∂uniform.prod (F.E.G.law i)) = _
    rw [integral_prod _ hf]
    change (∫ t, g t ∂uniform) = _
    rw [integral_congr_ae he,clip_time ht]
    rfl
  · have hh' := hf.integral_prod_left.congr he
    rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,uniform,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      inf_eq_right.mpr ht.2] at hh'
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hh'


private theorem hit_iff (h : F.base) (hg : Good F u w) (hi : i ∈ F.labels)
    (ht : (w.1 i).1 ∈ Ico 0 1) (t : ℝ) :
    w.1 i ∈ hit F (1-u) t ↔ (w.1 i).1 < t ∧ point w i ∈ ready F u w := by
  have hn : (w.1 i).1 ≠ u := by
    intro he
    have hm : point w i ∈ F.E.G.events (clock F u w) := by
      rw [early_events h hg]
      exact Or.inr ⟨i,hi,rfl⟩
    have hs : sure F u ∈ F.E.G.events (clock F u w) := by
      rw [early_events h hg]
      exact Or.inl rfl
    exact hi.2 (congrArg source (hg.2 hm hs he))
  rw [ready_point h hg hi]
  have hx := Ico_subset_Icc_self ht
  rcases hn.lt_or_gt with hlt | hgt
  · simp [hit,level,W_eq hx,Schedule.W,point,remaining,rem_eq hx,hlt,hlt.not_gt]
  · simp [hit,level,W_eq hx,Schedule.W,point,remaining,rem_eq hx,hgt,hgt.not_gt]

private theorem play_winner (h : F.base) (hg : Good F u w) (hu : u ∈ Ico 0 1)
    (ht : ∀ i ∈ F.labels, (w.1 i).1 ∈ Ico 0 1) (hi : i ∈ F.labels)
    (hw : w ∈ wins F (1-u) i) : first (ready F u w) = point w i := by
  obtain ⟨he,hp⟩ := (hit_iff h hg hi (ht _ hi) _).mp hw.1
  apply PS.Slots.first_eq_of_inj (ready_inj hg)
  refine ⟨hp,fun e hm => ?_⟩
  have hev := hm.1
  rw [early_events h hg] at hev
  rcases hev with rfl | ⟨j,hj,rfl⟩
  · have hs := (ready_sure h hg hu).mp hm
    rw [Schedule.stop,ite_eq_left (show 1-u ≤ F.plan.α from hs),sub_sub_cancel] at he
    exact he.le
  · by_cases hji : j = i
    · subst j; exact le_rfl
    exact le_of_not_gt fun hlt => hw.2 j ⟨hj,hji⟩
      ((hit_iff h hg hj (ht _ hj) _).mpr ⟨hlt,hm⟩)

private def lastPay (F : Reduction) (z : ℝ) :=
  (safe F F.labels z (F.plan.stop z)).indicator
    (fun _ => F.plan.stop z + if z ≤ F.a then F.d else 0)

private theorem paid_eq (h : F.base) (hg : Good F u w) (hu : u ∈ Ico 0 1)
    (ht : ∀ i ∈ F.labels, (w.1 i).1 ∈ Ico 0 1) (A : Finset ℕ) (ha : ↑A = F.labels) :
    paid F.E.G F.test (clock F u w) = lastPay F (1-u) w + ∑ i ∈ A, won F (1-u) i w := by
  change F.E.G.score (first (ready F u w)) = _
  have mem (j : ℕ) : j ∈ A ↔ j ∈ F.labels := by rw [← ha]; rfl
  by_cases hs : w ∈ safe F F.labels (1-u) (F.plan.stop (1-u))
  · have hzero : ∀ i ∈ A, won F (1-u) i w = 0 := by
      intro i hi
      exact indicator_of_notMem (show w ∉ wins F (1-u) i from fun hw =>
        hs i ((mem i).mp hi) hw.1) _
    rw [Finset.sum_eq_zero hzero,add_zero,lastPay,indicator_of_mem hs]
    have hn (i : ℕ) (hi : i ∈ F.labels) (hp : point w i ∈ ready F u w) :
        F.plan.stop (1-u) ≤ (w.1 i).1 :=
      le_of_not_gt fun hlt => hs i hi ((hit_iff h hg hi (ht i hi) _).mpr ⟨hlt,hp⟩)
    by_cases hz : 1-u ≤ F.a
    · have hstop : F.plan.stop (1-u) = u := by
        rw [Schedule.stop,ite_eq_left (show 1-u ≤ F.plan.α from hz),sub_sub_cancel]
      have hfirst : firstIn (ready F u w) (sure F u) := by
        refine ⟨(ready_sure h hg hu).mpr hz,fun e he => ?_⟩
        have hev := he.1
        rw [early_events h hg] at hev
        rcases hev with rfl | ⟨i,hi,rfl⟩
        · exact le_rfl
        · exact hstop ▸ hn i hi he
      rw [PS.Slots.first_eq_of_inj (ready_inj hg) hfirst,hstop,ite_eq_left hz]
      simp [Game.score,sure,elapsed,amount,rate_one h,bonus_zero h,min_eq_right hu.2.le,add_comm]
    · have hstop : F.plan.stop (1-u) = 1 := ite_eq_right hz
      have hem : ready F u w = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
        have hev := he.1
        rw [early_events h hg] at hev
        rcases hev with rfl | ⟨i,hi,rfl⟩
        · exact hz ((ready_sure h hg hu).mp he)
        · exact (ht i hi).2.not_ge (hstop ▸ hn i hi he)
      rw [hem,hstop,ite_eq_right hz]
      simp [Game.score,first,firstIn,expiry,elapsed,amount,rate_one h,bonus_zero h]
  · rw [lastPay,indicator_of_notMem hs,zero_add]
    change ¬ ∀ i ∈ F.labels, w.1 i ∉ hit F (1-u) (F.plan.stop (1-u)) at hs
    push Not at hs
    obtain ⟨i,hi,hq⟩ := hs
    obtain ⟨he,hp⟩ := (hit_iff h hg hi (ht i hi) _).mp hq
    obtain ⟨e,hm,hmin⟩ := exists_min_image _ Prod.fst (ready_fin h hg) ⟨_,hp⟩
    have hlt : e.1 < F.plan.stop (1-u) := lt_of_le_of_lt (hmin _ hp) he
    have hev := hm.1
    rw [early_events h hg] at hev
    rcases hev with rfl | ⟨j,hj,rfl⟩
    · have hz := (ready_sure h hg hu).mp hm
      rw [Schedule.stop,ite_eq_left (show 1-u ≤ F.plan.α from hz),sub_sub_cancel] at hlt
      exact (lt_irrefl u hlt).elim
    have hjw : w ∈ wins F (1-u) j := by
      refine ⟨(hit_iff h hg hj (ht _ hj) _).mpr ⟨hlt,hm⟩,fun k hk hh => ?_⟩
      obtain ⟨hk',hp'⟩ := (hit_iff h hg hk.1 (ht _ hk.1) _).mp hh
      exact hk'.not_ge (hmin _ hp')
    have hjf := play_winner h hg hu ht hj hjw
    rw [Finset.sum_eq_single_of_mem j ((mem j).mpr hj) (fun k hk hkj => ?_),hjf,won,
      indicator_of_mem hjw]
    · simp [Game.score,point,elapsed,amount,rate_one h,bonus_zero h,
        min_eq_right (ht j hj).2.le,add_comm]
    · apply indicator_of_notMem
      intro hkw
      have heq := (play_winner h hg hu ht ((mem k).mp hk) hkw).symm.trans hjf
      exact hkj (Nat.succ.inj (congrArg source heq))


private theorem time_ico : ∀ᵐ u ∂uniform, u ∈ Ico (0:ℝ) 1 := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  filter_upwards [Loss.uniform_mem,show ∀ᵐ u ∂uniform, u ≠ 1 by simp [ae_iff]]
    with u hu hn
  exact ⟨hu.1,hu.2.lt_of_ne hn⟩

private theorem payment_sum (h : F.base) (A : Finset ℕ) (ha : ↑A = F.labels) (z : ℝ) :
    payment F z = fun t => ∑ i ∈ A, part F z i t := by
  let := (finite_labels h).fintype
  funext t
  rw [payment,tsum_fintype]
  exact (Finset.sum_subtype (p := (· ∈ F.labels)) A (fun i => by rw [← ha]; rfl)
    (fun i => part F z i t)).symm

private theorem cond_pay (h : F.base) (hr : Regular F) :
    ∀ᵐ u ∂uniform, (∫ w, paid F.E.G F.test (clock F u w) ∂F.E.G.sample) =
      terminal F (1-u) + ∫ t in (0:ℝ)..F.plan.stop (1-u), payment F (1-u) t := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have hτ : ∀ᵐ w ∂F.E.G.sample, ∀ i ∈ F.labels, (w.1 i).1 ∈ Ico 0 1 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    have := Loss.prob h hi
    exact (measurePreserving_fst.comp (label_marginal hB i hi.1)).quasiMeasurePreserving.ae
      time_ico
  let A := (finite_labels h).toFinset
  have ha : (A : Set ℕ) = F.labels := Set.Finite.coe_toFinset _
  filter_upwards [good_ae h,time_ico] with u hg hu
  have hz : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2.le,sub_le_self _ hu.1⟩
  have he : (fun w => paid F.E.G F.test (clock F u w)) =ᵐ[F.E.G.sample]
      fun w => lastPay F (1-u) w + ∑ i ∈ A, won F (1-u) i w := by
    filter_upwards [hg,hτ] with w hw ht
    exact paid_eq h hw hu ht A ha
  have hm : MeasurableSet (safe F F.labels (1-u) (F.plan.stop (1-u))) :=
    safe_meas hr F.labels (1-u) measurable_const
  have hi (i : ℕ) (hi : i ∈ A) : i ∈ F.labels := ha ▸ show i ∈ (A : Set ℕ) from hi
  have hw (i : ℕ) (hi' : i ∈ A) := won_int h hr (1-u) (hi i hi')
  rw [integral_congr_ae he,lastPay,integral_add ((integrable_const _).indicator hm)
      (integrable_finsetSum A hw),integral_finsetSum A hw]
  rw [integral_indicator_const _ hm,smul_eq_mul,safe_prob h hr Subset.rfl _ (stop_mem _ hz),
    terminal,payment_sum h A ha,intervalIntegral.integral_finsetSum
      (f := fun i => part F (1-u) i) (fun i hi' => (won_mean h hr (hi i hi') hz).2)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi' => (won_mean h hr (hi i hi') hz).1)

theorem pay (h : F.base) (hp : F.standard) :
    F.copy = (∫ z in (0:ℝ)..1, terminal F z) + F.plan.average (payment F) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have hr := regular_plan h hp
  have hl := test_legal h hr
  have hpull := (clock_map h).integrable_comp_of_integrable
    (paid_int hB hl (fun _ _ _ => rfl))
  let p (z : ℝ) := ∫ t in (0:ℝ)..F.plan.stop z, payment F z t
  have hs : Integrable (fun u => terminal F (1-u) + p (1-u)) uniform :=
    hpull.integral_prod_left.congr (cond_pay h hr)
  have ht := flip_int (f := terminal F)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (terminal_int h hr))
  have hi : Integrable (fun u => p (1-u)) uniform := by
    exact (hs.sub ht).congr (Eventually.of_forall fun u => add_sub_cancel_left _ _)
  simp only [Function.comp_def,Function.uncurry] at hpull
  rw [Reduction.copy,← paid_value hB hl (fun _ _ _ => rfl),← integral_pull (clock_map h)
    (paid_meas hl)]
  change (∫ z, paid F.E.G F.test (clock F z.1 z.2) ∂uniform.prod F.E.G.sample) = _
  rw [integral_prod _ hpull,integral_congr_ae (cond_pay h hr),integral_add ht hi,
    flip_mean (terminal F),flip_mean p,Schedule.average,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  rfl

end Sharp.Fixed.Copy

