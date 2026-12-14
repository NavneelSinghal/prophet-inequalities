module

public import ProphetSecretary.Proofs.Prices.EarlyData
public import ProphetSecretary.Proofs.Prices.AreaBounds
public import ProphetSecretary.Proofs.Prices.AreaLip
public import ProphetSecretary.Proofs.Games.CalLabelLaw
import all ProphetSecretary.Proofs.Games.TrialFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ran.tex:1069–1085, 1119–1121. Refreshing the distinguished
clock leaves all previous decisions unchanged. Thus the complement
of an early selection is exactly the event of reaching this clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS Area
variable {E : Normal}

private theorem reach_insert (h : E.valid) {x t : ℝ} {w : Sample}
    (ht : t ∈ Ioc (0:ℝ) 1) (hd : (E.G.events (refresh 0 (t,x) w)).InjOn Prod.fst)
    (hf : let U := eligible E.G.optimal 0 (E.G.events (refresh 0 (t,x) w))
          U.Nonempty → ∃ e, firstIn U e) :
    E.G.H 1 t w ↔ ¬ (E.G.picked (refresh 0 (t,x) w)).1 < t := by
  let U := E.G.events (refresh 0 (t,x) w)
  let D := {a ∈ E.G.events w | 1 = 0 ∨ source a ≠ 1}
  let S := eligible E.G.optimal 0 U
  have he : U = insert (t,1,x) D := Cal.Label.fresh_events (active h) x t w
  have hiff (a : Event) (ha : a.1 < t) : a ∈ S ↔ a ∈ eligible E.G.optimal 0 D := by
    have hu : a ∈ U ↔ a ∈ D := by
      rw [he,mem_insert_iff,or_iff_right (show a ≠ (t,1,x) by rintro rfl; exact lt_irrefl _ ha)]
    have hist : {b ∈ U | b.1 < a.1} = {b ∈ D | b.1 < a.1} := by
      ext b
      rw [he]
      exact ⟨fun hb => ⟨hb.1.resolve_left (by rintro rfl; exact ha.not_ge hb.2.le),hb.2⟩,
        fun hb => ⟨Or.inr hb.1,hb.2⟩⟩
    simp only [S,eligible,mem_ofPred_eq,hu,hist]
  change E.G.H 1 t w ↔ ¬ (first S).1 < t
  constructor
  · intro hm
    rw [first]
    split
    · rename_i hu
      exact fun ha => ha.not_ge (hm _ ((hiff _ ha).mp hu.exists.choose_spec.1))
    · exact not_lt_of_ge (ht.2.trans one_lt_two.le)
  intro hn a ha
  by_contra! hlt
  have hm := (hiff a hlt).mpr ha
  obtain ⟨e,he⟩ := hf ⟨a,hm⟩
  have hu : ∃! e, firstIn S e := ⟨e,he,fun b hb =>
    hd hb.1.1 he.1.1 (le_antisymm (hb.2 _ he.1) (he.2 _ hb.1))⟩
  rw [first,dite_eq_left hu] at hn
  exact hn ((hu.exists.choose_spec.2 a hm).trans_lt hlt)

private def alive (E : Normal) (z : Sample × ℝ) :=
  if E.G.H 1 z.2 z.1 then (1:ℝ) else 0

private theorem alive_meas (h : E.valid) : Measurable (alive E) :=
  Measurable.ite (measurableSet_setOfPred.mpr (measurable_H (bound h) h.1.1.2.1 1))
    measurable_const measurable_const

private theorem alive_int (h : E.valid) :
    Integrable (alive E) (E.G.sample.prod uniform) := by
  have := sample_prob (bound h)
  exact Integrable.of_bound (alive_meas h).aestronglyMeasurable 1
    (.of_forall fun _ => by unfold alive;split <;> simp)

theorem reach (h : E.valid) : Trial.pay E.G E.G E.G 1 (fun _ => 1) = 1 - pre E := by
  have := sample_prob (bound h)
  have := ((bound h).2.2.1 0 (active h)).1.1
  have hl := Cut.legal_opt (bound h) h.1.1.2.1 h.1.2.1
  have hm : Measurable E.G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  let D := {w : Sample | (E.G.picked w).1 < (w.1 0).1}
  have hd : MeasurableSet D := measurableSet_lt hm.fst
    (((measurable_pi_apply 0).comp measurable_fst).fst)
  obtain ⟨_,hf⟩ := (Measure.ae_ae_of_ae_prod hl.2.2).exists
  have mp := Cal.Label.put_map (bound h) (active h)
  let f := Dᶜ.indicator (fun _ => (1:ℝ))
  have hp : (∫ w, f w ∂E.G.sample) = 1 - pre E := by
    unfold f
    rw [integral_indicator hd.compl,setIntegral_const,smul_eq_mul,
      mul_one,probReal_compl_eq_one_sub hd]
    rfl
  rw [← hp,← integral_pull mp (measurable_const.indicator hd.compl)]
  have he := (mp.quasiMeasurePreserving.ae hf).and
    (mp.quasiMeasurePreserving.ae (times_distinct (bound h)))
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hs : ∀ᵐ z ∂((E.G.law 0).prod uniform).prod E.G.sample,
      f (Cal.Label.put 0 z) = alive E (z.2,z.1.2) := by
    filter_upwards [he,measurePreserving_fst.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae ht)] with z hz ht'
    have hw := reach_insert h (x:=z.1.1) (w:=z.2) ht' hz.2 hz.1
    simp only [f,indicator,mem_compl_iff,D,mem_ofPred_eq,alive,hw,Cal.Label.put]
    simp [refresh]
  rw [integral_congr_ae hs]
  have hi' : Integrable (fun z : (ℝ × ℝ) × Sample => alive E (z.2,z.1.2))
      (((E.G.law 0).prod uniform).prod E.G.sample) :=
    Integrable.of_bound ((alive_meas h).comp
      (measurable_snd.prodMk measurable_fst.snd)).aestronglyMeasurable 1
      (.of_forall fun _ => by unfold alive;split <;> simp)
  rw [integral_prod _ hi',integral_prod _ hi'.integral_prod_left]
  simp only [integral_const,probReal_univ,one_smul]
  exact integral_integral_swap (alive_int h)


private theorem reach_lower_time (h : E.valid) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    exp (-E.rate*t) ≤ ∫ w, alive E (w,t) ∂E.G.sample := by
  have := sample_prob (bound h)
  have he : E.G.subset E.ordinary.active 1 = E.ordinary := by
    have hs : E.ordinary.active ⊆ E.G.active := fun _ hi => hi.1
    simp only [Game.subset,inter_eq_right.mpr hs,one_mul,ENNReal.ofReal_one,one_smul]
    rfl
  have hp := reach_lower h (S:=E.ordinary.active) le_rfl (s:=1) ⟨zero_le_one,le_rfl⟩ ht
  dsimp only at hp
  rw [he,← (project h).measureReal_preimage (First.reach_meas E.ordinary t).nullMeasurableSet] at hp
  have hm : MeasurableSet {w | E.G.H 1 t w} :=
    measurable_prodMk_right (measurableSet_setOfPred.mpr (measurable_H (bound h) h.1.1.2.1 1))
  have hi : (∫ w, alive E (w,t) ∂E.G.sample) = E.G.sample.real {w | E.G.H 1 t w} := by
    rw [← mul_one (E.G.sample.real _),← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
    rfl
  rw [hi]
  refine hp.trans (measureReal_mono ?_)
  intro w hw e ha
  have hu : E.ordinary.events (Pending.project E.ordinary.active w) = E.ordinary.events w := by
    unfold events
    congr 1
    exact image_congr fun i hi => by simp [Pending.project,Pending.mark,hi]
  refine hw e ?_ ((mul_nonneg (le_max_left _ _) (bound h).2.1).trans_lt
    ((wait_le_price (bound h) h.1.1.2.1 _ e).trans_lt ha.2))
  rw [hu]
  rcases ha.1 with ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,hne⟩
  · exact Or.inl ⟨i,⟨hi,hne.resolve_left one_ne_zero⟩,rfl⟩
  exact Or.inr ⟨p,hp,rfl⟩

theorem pre_le (h : E.valid) : pre E ≤ 1 - T₀ E.rate := by
  have := sample_prob (bound h)
  apply le_sub_comm.mpr
  rw [← reach h,T₀,intervalIntegral.integral_of_le zero_le_one]
  change (∫ u, exp (-E.rate*u) ∂uniform) ≤ ∫ w, ∫ t, alive E (w,t) ∂uniform ∂E.G.sample
  rw [integral_integral_swap (f:=fun w t => alive E (w,t)) (alive_int h)]
  have he : IntervalIntegrable (fun u => exp (-E.rate*u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine integral_mono_ae he.1 (alive_int h).integral_prod_right ?_
  exact (show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc).mono
    fun _ ht => reach_lower_time h (Ioc_subset_Icc_self ht)


/-! The gain on rejection is the positive part of the continuation
price minus the proposal. Capping this gain at width s gives a
difference of call payoffs and a constant on the reached paths. -/
private theorem rejection_int (h : E.valid) (ht : 0 ≤ top E) :
    Integrable (Trial.due E.G E.G 1 (fun v => pos (v-top E))) (E.G.sample.prod uniform) := by
  have := sample_prob (bound h)
  have hc : Continuous (fun v => pos (v-top E)) := by unfold pos;fun_prop
  refine Integrable.of_bound ((hc.measurable.comp
    (measurable_W (bound h) h.1.1.2.1 1)).ite
    (measurableSet_setOfPred.mpr (measurable_H (bound h) h.1.1.2.1 1))
    measurable_const).aestronglyMeasurable (E.G.V + E.G.J) (.of_forall fun z => ?_)
  have hp := add_nonneg (bound h).1 (bound h).2.1
  let t := max 0 (min 1 z.2)
  have hu : 1-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Trial.clamp_mem z.2).2,sub_le_self _ (Trial.clamp_mem z.2).1⟩
  have he := V_upper (bounded_subset (bound h) (E.ordinary.pending z.1 t) hu)
  change E.G.W 1 t z.1 ≤ E.G.V + (1-t)*E.G.J + |E.G.bonus| at he
  rw [h.1.1.2.1,abs_zero,add_zero] at he
  rw [Trial.due,Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ ht).trans (he.trans
      (add_le_add le_rfl (mul_le_of_le_one_left (bound h).2.1 hu.2)))) hp
  simpa

private theorem rejection_cap (h : E.valid) (ht : 0 ≤ top E) {s : ℝ} (hs : 0 ≤ s) :
    s*(1-pre E) + E.G.A 1 (top E) ≤ reject E + E.G.A 1 (top E+s) := by
  have := sample_prob (bound h)
  have hi (x : ℝ) (hx : 0 ≤ x) :
      Integrable (Trial.due E.G E.G 1 (fun v => pos (x-v))) (E.G.sample.prod uniform) := by
    refine Trial.due_int (bound h) (bound h) h.1.1.2.1 (bound h) h.1.1.2.1 1
      (by unfold pos;fun_prop) (K:=x) ?_
    intro v hv
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hv) hx
  have ha (x : ℝ) (hx : 0 ≤ x) : E.G.A 1 x =
      ∫ z, Trial.due E.G E.G 1 (fun v => pos (x-v)) z ∂E.G.sample.prod uniform := by
    rw [integral_prod _ (hi x hx),← Trial.as_due]
    simp only [A,Trial.pay,intervalIntegral.integral_of_le zero_le_one,
      uniform,ind,ite_mul,one_mul,zero_mul]
  have hr : 1-pre E = ∫ z, alive E z ∂E.G.sample.prod uniform := by
    rw [← reach h,integral_prod _ (alive_int h)]
    rfl
  have hj := rejection_int h ht
  have hx := add_nonneg ht hs
  rw [hr,ha _ ht,ha _ hx,reject,Trial.as_due,← integral_prod _ hj,← integral_const_mul,
    ← integral_add ((alive_int h).const_mul _) (hi _ ht),← integral_add hj (hi _ hx)]
  refine integral_mono (((alive_int h).const_mul _).add (hi _ ht)) (hj.add (hi _ hx)) ?_
  intro z
  simp only [alive,Trial.due]
  split
  · let v := E.G.W 1 (max 0 (min 1 z.2)) z.1
    change s*1 + pos (top E-v) ≤ pos (v-top E) + pos (top E+s-v)
    have he : pos (top E-v) = top E-v + pos (v-top E) := by
      unfold pos
      rcases le_total (top E) v with hle|hle
      · rw [max_eq_right (sub_nonpos.mpr hle),max_eq_left (sub_nonneg.mpr hle)]
        ring
      rw [max_eq_left (sub_nonneg.mpr hle),max_eq_right (sub_nonpos.mpr hle),add_zero]
    rw [he]
    linarith only [show top E+s-v ≤ pos (top E+s-v) from le_max_left _ _]
  simp


/-! By the price slope bound, the increase of R above b is bounded
by the linear function with slope 1/T₀. Integrating gives the area
of the triangle in the rejection estimate. -/
private theorem rejection_triangle (h : E.valid) (ht : 0 ≤ top E) {m : ℝ} (hm : 0 ≤ m) :
    let T := T₀ E.rate
    E.G.A 1 (top E + T*m) - E.G.A 1 (top E) ≤
      T*m*E.G.R 1 (top E) + T*m^2/2 := by
  intro T
  let b := top E
  let u := b+T*m
  have hT : 0 < T := Movement.T₀_pos _
  have hu : b ≤ u := le_add_of_nonneg_right (mul_nonneg hT.le hm)
  have hi : IntervalIntegrable (E.G.R 1) volume b u := (R_mono h).intervalIntegrable
  have hw : (∫ x in b..u, T*(E.G.R 1 x-E.G.R 1 b)) ≤ ∫ x in b..u, x-b :=
    intervalIntegral.integral_mono_on hu ((hi.sub intervalIntegrable_const).const_mul T)
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)
      (fun _ hx => lip_R h ht hx.1)
  have hd := Cal.A_deriv (bound h) h.1.1.2.1 h.1.2.1 1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    intervalIntegral.integral_sub (f := fun x : ℝ => x)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul] at hw
  apply le_of_mul_le_mul_left _ hT
  unfold u b at hw
  linarith only [hw]

theorem reject_ge (h : E.valid) (hb : E.d < top E) (hp : pre E ≤ (data E).preMax)
    (hc : c ≤ high) :
    T₀ E.rate/2 * pos (1-(data E).preMax-high+high*(data E).z)^2 ≤ reject E := by
  let m := pos (1-(data E).preMax-high+high*(data E).z)
  have hm : 0 ≤ m := le_max_right _ _
  have ht := ((d_pos h).trans hb).le
  have hz : (1-(data E).preMax-high+high*(data E).z) ≤ 1 - pre E - E.G.R 1 (top E) := by
    rw [z_eq h,(R_cal h ((d_pos h).trans hb) (top_support h)).1]
    have hn : 0 ≤ E.F (top E) := measureReal_nonneg
    linarith only [hp,mul_le_mul_of_nonneg_right hc hn]
  have hl : m^2 ≤ m*(1-pre E-E.G.R 1 (top E)) := by
    unfold m pos
    rcases le_total (1-(data E).preMax-high+high*(data E).z) 0 with hle|hle
    · simp [max_eq_right hle]
    rw [max_eq_left hle,sq]
    exact mul_le_mul_of_nonneg_left hz hle
  have hT := Movement.T₀_pos E.rate
  have hu := rejection_triangle h ht hm
  dsimp only at hu
  change T₀ E.rate/2*m^2 ≤ reject E
  linarith only [hu,rejection_cap h ht (mul_nonneg hT.le hm),mul_le_mul_of_nonneg_left hl hT.le]

end Sharp.Prices.Early

