module

public import ProphetSecretary.Proofs.Games.Ignore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Rare large prizes, as in eq:jackpot of ps/limits.tex and Proposition
at:universal. A stream paying H has mean count J/H. Its first arrival
matters only up to the stopping time in the absence of that stream. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Game.Prize
open PS.Slots
variable {G : Game} {B H J : ℝ} {ν : Law}

def hit (t : ℝ) (b : Batch) : ℝ := ind (∃ i : ℕ, i < b.1 ∧ (b.2 i).1 ≤ t)

theorem measurable_hit : Measurable (fun z : ℝ × Batch => hit z.1 z.2) := by
  have hm : MeasurableSet {z : ℝ × Batch | ∃ i : ℕ, i < z.2.1 ∧ (z.2.2 i).1 ≤ z.1} := by
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    exact (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd.snd).fst measurable_fst)
  exact Measurable.ite hm measurable_const measurable_const

theorem hit_eq (t : ℝ) (b : Batch) :
    hit t b = (avoid (Iic t ×ˢ univ))ᶜ.indicator (fun _ => (1:ℝ)) b := by
  simp [hit, ind, indicator, avoid, disjoint_left, cloud]

theorem hit_mem (t : ℝ) (b : Batch) : hit t b ∈ Icc (0:ℝ) 1 := by
  unfold hit ind
  split <;> simp

theorem hit_mean (ν : Law) [IsFiniteMeasure ν] {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ b, hit t b ∂batchLaw ν) = 1 - exp (-(t * ν.real univ)) := by
  have hm := avoid_measurable (measurableSet_Iic (a:=t) |>.prod (MeasurableSet.univ (α:=ℝ)))
  have ht' : uniform.real (Iic t) = t := by
    rw [uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      min_eq_right ht.2,Real.volume_real_Ioc_of_le ht.1,sub_zero]
  simp_rw [hit_eq]
  rw [integral_indicator hm.compl, setIntegral_const, smul_eq_mul, mul_one, measureReal_compl hm,
    probReal_univ, measureReal_def, avoid_probability _ (measurableSet_Iic.prod .univ),
    ENNReal.toReal_ofReal (exp_pos _).le,measureReal_def,Measure.prod_prod,
    ENNReal.toReal_mul,← measureReal_def,ht']
  rfl


theorem first_unchanged {E D : Set Event} {r : Policy} {u : ℝ} {a : Event}
    (ha : first (eligible r u E) = a) (h : a ≠ expiry)
    (hd : ∀ d ∈ D, a.1 < d.1) : first (eligible r u (E ∪ D)) = a := by
  have he (d : Event) (ht : d.1 ≤ a.1) : d ∈ eligible r u (E ∪ D) ↔ d ∈ eligible r u E := by
    have hist : {b ∈ E ∪ D | b.1 < d.1} = {b ∈ E | b.1 < d.1} := by
      ext b
      exact ⟨fun hb => ⟨hb.1.resolve_right (fun k => (hd b k).not_ge (hb.2.le.trans ht)),hb.2⟩,
        fun hb => ⟨Or.inl hb.1,hb.2⟩⟩
    simp only [eligible,mem_ofPred_eq]
    rw [hist,mem_union]
    have hn : d ∉ D := fun hh => (hd d hh).not_ge ht
    simp [hn]
  have hu : ∃! e, firstIn (eligible r u E) e := by
    by_contra hn
    rw [first,dite_eq_right hn] at ha
    exact h ha.symm
  rw [first,dite_eq_left hu] at ha
  have hf : firstIn (eligible r u E) a := ha ▸ hu.exists.choose_spec
  have hg : firstIn (eligible r u (E ∪ D)) a :=
    ⟨(he a le_rfl).mpr hf.1,fun d hd' => le_of_not_gt fun lt =>
      lt.not_ge (hf.2 d ((he d lt.le).mp hd'))⟩
  have hg' : ∃! e, firstIn (eligible r u (E ∪ D)) e := by
    refine ⟨a,hg,fun d hd' => hu.unique ?_ hf⟩
    have ht := hd'.2 _ hg.1
    exact ⟨(he d ht).mp hd'.1, fun e he' => ht.trans (hf.2 e he')⟩
  rw [first,dite_eq_left hg']
  exact hg'.unique hg'.exists.choose_spec hg



theorem play_bound {r : Policy} {u : ℝ} {E : Set Event} {b : Batch}
    (ht : ∀ e ∈ E, e.1 ∈ Ioc (0:ℝ) 1) (ht' : ∀ e ∈ pointsOf b, e.1 ≤ 1)
    (hH : ∀ e ∈ E ∪ pointsOf b, amount e ≤ H)
    (h0 : ∀ e ∈ E, 0 ≤ amount e) (hp : 0 ≤ H) :
    let a := first (eligible r u E)
    amount (first (eligible r u (E ∪ pointsOf b))) ≤ amount a + H * hit (elapsed a) b := by
  intro a
  have ha : a ∈ E ∨ a = expiry := by
    unfold a first
    split_ifs with h
    · exact Or.inl h.exists.choose_spec.1.1
    · exact .inr rfl
  unfold hit ind
  split_ifs with he
  · have hn : 0 ≤ amount a := ha.elim (h0 _) (fun h => h.symm ▸ (show 0 ≤ amount expiry from le_rfl))
    rw [mul_one]
    apply le_trans _ (le_add_of_nonneg_left hn)
    unfold first
    split_ifs with h
    · exact hH _ h.exists.choose_spec.1.1
    · exact hp
  · have hlate : ∀ e ∈ pointsOf b, elapsed a < e.1 := by
      rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact lt_of_not_ge (fun h => he ⟨i,hi,h⟩)
    rw [mul_zero,add_zero]
    by_cases hn : a = expiry
    · have hD : pointsOf b = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e h
        have h1 : elapsed a = 1 := by rw [hn]; norm_num [elapsed,expiry]
        exact (hlate e h).not_ge ((ht' e h).trans_eq h1.symm)
      rw [hD,union_empty]
    · have hel : elapsed a = a.1 := min_eq_right (ht _ (ha.resolve_right hn)).2
      rw [first_unchanged (a:=a) rfl hn (hel ▸ hlate : ∀ e ∈ pointsOf b, a.1 < e.1)]

def marks (J H : ℝ) : Law := ENNReal.ofReal (J/H) • Measure.dirac H

theorem marks_pos (J : ℝ) (hp : 0 < H) : positiveMarks (marks J H) H :=
  (show positiveMarks (Measure.dirac H) H from
    ⟨measure_lt_top _ _,by simp [hp]⟩).smul ENNReal.ofReal_lt_top

theorem marks_total (hJ : 0 ≤ J) (hp : 0 < H) :
    (marks J H).real univ = J/H := by
  simp [measureReal_def,marks,ENNReal.toReal_ofReal (div_nonneg hJ hp.le)]

theorem widen (h : G.bounded B) (hBH : B ≤ H) : G.bounded H :=
  ⟨h.1.trans hBH, h.2.1, fun i hi => ⟨(h.2.2.1 i hi).1,
    (h.2.2.1 i hi).2.mono fun _ hx => hx.trans hBH⟩,
    h.2.2.2.1.mono fun _ hx => ⟨hx.1,hx.2.trans hBH⟩, h.2.2.2.2⟩



section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {a x t : Ω → ℝ}

def gain (H : ℝ) (a x t : Ω → ℝ) (z : Ω × Batch) :=
  a z.1 + (H - x z.1) * hit (t z.1) z.2

theorem gain_meas (H : ℝ) (ha : Measurable a) (hx : Measurable x) (ht : Measurable t) :
    Measurable (gain H a x t) :=
  (ha.comp measurable_fst).add ((measurable_const.sub (hx.comp measurable_fst)).mul
    (measurable_hit.comp ((ht.comp measurable_fst).prodMk measurable_snd)))

theorem hit_int {α : Type} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {f : α → ℝ × Batch} (hf : Measurable f) :
    Integrable (fun z => hit (f z).1 (f z).2) ρ := by
  refine (integrable_const (1:ℝ)).mono' (measurable_hit.comp hf).aestronglyMeasurable ?_
  exact .of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hit_mem _ _).1]
    exact (hit_mem _ _).2

theorem gain_int [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (H : ℝ)
    (ha : Integrable a μ) (hx : Integrable x μ) (ht : Measurable t) :
    Integrable (gain H a x t) (μ.prod (batchLaw ν)) := by
  have ha' := (measurePreserving_fst (ν := batchLaw ν)).integrable_comp_of_integrable ha
  have hx' := (measurePreserving_fst (ν := batchLaw ν)).integrable_comp_of_integrable
    ((integrable_const H).sub hx)
  refine ha'.add (hx'.norm.mono' (hx'.aestronglyMeasurable.mul
    (measurable_hit.comp ((ht.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable) ?_)
  refine .of_forall fun z => ?_
  change ‖(H-x z.1)*hit (t z.1) z.2‖ ≤ ‖H-x z.1‖
  rw [norm_mul,Real.norm_eq_abs (hit _ _),abs_of_nonneg (hit_mem _ _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (hit_mem _ _).2

omit [MeasurableSpace Ω] in
theorem gain_mean [IsFiniteMeasure ν] {w : Ω} (ht : t w ∈ Icc 0 1) :
    (∫ b, gain H a x t (w,b) ∂batchLaw ν) =
      a w + (H-x w)*(1 - exp (-(t w * ν.real univ))) := by
  have hh : Integrable (hit (t w)) (batchLaw ν) := hit_int (measurable_const.prodMk measurable_id)
  simp only [gain]
  rw [integral_add (integrable_const (a w)) (hh.const_mul (H - x w)),integral_const_mul,
    hit_mean ν ht,integral_const,probReal_univ,one_smul]

end



theorem prophet_step (J : ℝ) (hp : 0 < H) (x : ℝ) :
    exp (-(J/H)) * (J+x) ≤ x + (H-x) * (1-exp (-(J/H))) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (J/H))
    (mul_nonneg hp.le (exp_pos (-(J/H))).le)
  rw [mul_assoc H _ (exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at he
  have hs : H * (J/H) = J := mul_div_cancel₀ J hp.ne'
  rw [mul_add,mul_one,mul_right_comm H _ (J/H),hs] at he
  linarith

theorem prophet_lower (h : G.bounded H) (h0 : G.J = 0) (hJ : 0 ≤ J) (hp : 0 < H) :
    exp (-(J/H)) * ({G with J := J} : Game).P ≤ (G.addStream (marks J H)).P := by
  let ν := marks J H
  have hν := marks_pos J hp
  have hn : ∀ᵐ x ∂ν, x = H := Measure.ae_smul_measure (by simp : ∀ᵐ x ∂Measure.dirac H, x = H) _
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have := sample_prob h
  have hadd := bounded_addStream h hν
  obtain ⟨μ,hm,ha,hb,he⟩ := superpose h hν.1 (hν.2.mono fun _ hx => hx.1.le) hadd
  let F := gain H G.M G.M (fun _ => 1)
  have hi : Integrable F (G.sample.prod (batchLaw ν)) :=
    gain_int H (integrable_M h) (integrable_M h) measurable_const
  have hF : Measurable F := gain_meas H G.measurable_M G.measurable_M measurable_const
  change exp (-(J/H)) * (J + ∫ ω, G.M ω ∂G.sample) ≤
    G.J + ∫ ω, (G.addStream ν).M ω ∂(G.addStream ν).sample
  rw [h0,zero_add]
  calc
    _ = ∫ ω, exp (-(J/H)) * (J + G.M ω) ∂G.sample := by
      rw [integral_const_mul,integral_add (integrable_const _) (integrable_M h),integral_const,
        probReal_univ,one_smul]
    _ ≤ ∫ z, F z ∂G.sample.prod (batchLaw ν) := by
      rw [integral_prod F hi]
      refine integral_mono_ae (((integrable_const J).add (integrable_M h)).const_mul _) hi.integral_prod_left ?_
      refine .of_forall fun w => ?_
      dsimp only [F]
      rw [gain_mean (w:=w) (t:=fun _ => 1) ⟨zero_le_one,le_rfl⟩,
        one_mul]
      dsimp [ν]
      rw [marks_total hJ hp]
      exact prophet_step J hp _
    _ ≤ _ := by
      rw [← integral_pull hb hF, ← integral_pull ha (G.addStream ν).measurable_M]
      refine integral_mono_ae (hb.integrable_comp_of_integrable hi)
        (ha.integrable_comp_of_integrable (integrable_M hadd)) ?_
      filter_upwards [he,ha.quasiMeasurePreserving.ae (amounts_bounded hadd),
        (measurePreserving_snd.comp hb).quasiMeasurePreserving.ae (cloud_ae hn)] with z hz hu hc
      have hh : BddAbove (insert (0:ℝ) (amount '' (G.addStream ν).events (jointAdded z))) := by
        refine ⟨H,?_⟩
        rintro _ (rfl | ⟨e,he,rfl⟩)
        · exact hp.le
        · exact hu e he
      simp only [F,gain,hit,ind]
      split_ifs with ht
      · obtain ⟨i,hi,ht⟩ := ht
        rw [mul_one,add_sub_cancel]
        have he' : (jointBase z).2.2 i ∈ cloud (jointBase z).2 := ⟨i,hi,rfl⟩
        have hx := hc _ he'
        apply le_csSup hh
        rw [show (G.addStream ν).events (jointAdded z) = _ from hz]
        exact Or.inr ⟨(((jointBase z).2.2 i).1,0,((jointBase z).2.2 i).2), Or.inr ⟨_,he',rfl⟩,hx⟩
      · rw [mul_zero,add_zero]
        exact csSup_le_csSup hh (insert_nonempty _ _)
          (insert_subset_insert (image_mono (by
            rw [show (G.addStream ν).events (jointAdded z) = _ from hz]
            exact subset_union_left)))



theorem online_step (J : ℝ) (hp : 0 < H) (t : ℝ) :
    H * (1-exp (-(t * (J/H)))) ≤ J*t := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t * (J/H)))) hp.le
  have hd : H * (t * (J/H)) = J*t := by field_simp
  linarith

theorem online_upper (h : G.bounded H) (h0 : G.J = 0) (hb0 : G.bonus = 0)
    (hJ : 0 ≤ J) (hp : 0 < H) :
    (G.addStream (marks J H)).V ≤ ({G with J := J} : Game).V := by
  let ν := marks J H
  let L := G.addStream ν
  let R : Game := {G with J := J}
  have hν : positiveMarks ν H := marks_pos J hp
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have := sample_prob h
  have hadd := bounded_addStream h hν
  have hR : R.bounded H := ⟨h.1,hJ,h.2.2⟩
  obtain ⟨μ,hm,ha,hb,he⟩ := superpose h hν.1 (hν.2.mono fun _ hx => hx.1.le) hadd
  refine csSup_le ⟨_,wait,L.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hg : G.Legal (earliest r) := legal_earliest (G := L) (H := G) rfl hr
  have hRr : R.Legal (earliest r) := hg
  let a := fun z => amount (G.play (earliest r) z)
  let t := fun z => elapsed (G.play (earliest r) z)
  let F := gain H a (fun _ => 0) t
  have hta : Measurable t := measurable_const.min hg.1.fst
  have hma : Measurable a := hg.1.snd.snd
  have hia : Integrable a (uniform.prod G.sample) := by
    simpa only [score,h0,hb0,zero_mul,add_zero] using integrable_score h hg
  have hF : Measurable F := gain_meas H hma measurable_const hta
  have hi : Integrable F ((uniform.prod G.sample).prod (batchLaw ν)) :=
    gain_int H hia (integrable_const _) hta
  have hva := (MeasurePreserving.id uniform).prod ha
  have hvb := ((measurePreserving_prodAssoc uniform G.sample (batchLaw ν)).symm _).comp
    ((MeasurePreserving.id uniform).prod hb)
  have hlo := amounts_ae h (p:=fun x => 0 ≤ x) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
    (h.2.2.2.1.mono fun _ hx => hx.1)
  have hh := measurePreserving_fst.comp hb
  have mp := measurePreserving_snd (μ := uniform) (ν := μ)
  refine le_trans ?_ (value_le_V hR hRr)
  calc
    _ ≤ ∫ z, F z ∂(uniform.prod G.sample).prod (batchLaw ν) := by
      change (∫ z, L.score (L.play r z) ∂uniform.prod L.sample) ≤ _
      rw [← integral_pull hvb hF,← integral_pull hva (g:=fun z => L.score (L.play r z))
        (L.measurable_score.comp hr.1)]
      refine integral_mono_ae (hva.integrable_comp_of_integrable (integrable_score hadd hr))
        (hvb.integrable_comp_of_integrable hi) ?_
      filter_upwards [mp.quasiMeasurePreserving.ae he,(ha.comp mp).quasiMeasurePreserving.ae
        (amounts_bounded hadd),(ha.comp mp).quasiMeasurePreserving.ae (times_ae hadd),
        (hh.comp mp).quasiMeasurePreserving.ae hlo,
        (hh.comp mp).quasiMeasurePreserving.ae (times_ae h)] with z hz hhi ht hlo' ht'
      change L.score (L.play r (z.1,jointAdded z.2)) ≤
        a (z.1,(jointBase z.2).1) + (H-0) * hit (t (z.1,(jointBase z.2).1)) (jointBase z.2).2
      have he' : L.events (jointAdded z.2) = G.events (jointBase z.2).1 ∪ pointsOf (jointBase z.2).2 := hz
      have hh' : ∀ e ∈ L.events (jointAdded z.2), amount e ≤ H := hhi
      rw [he'] at hh'
      have htime : ∀ e ∈ pointsOf (jointBase z.2).2, e.1 ≤ 1 :=
        fun e he => (ht e (show e ∈ L.events (jointAdded z.2) from by rw [he']; exact Or.inr he)).2
      simp only [score,show L.J = 0 from h0, show L.bonus = 0 from hb0,zero_mul,add_zero,
        sub_zero,a,t,play_earliest]
      simp only [play,he']
      exact play_bound (r := r) (u := z.1) ht' htime hh' hlo' hp.le
    _ ≤ _ := by
      rw [integral_prod F hi]
      refine integral_mono_ae hi.integral_prod_left (integrable_score hR hRr) ?_
      filter_upwards [(measurePreserving_snd (μ:=uniform)).quasiMeasurePreserving.ae
        (times_ae h)] with z hz
      have hzt : t z ∈ Icc 0 1 := by
        rcases G.play_mem_or_expiry (earliest r) z with hh|hh
        · exact ⟨le_min zero_le_one (hz _ hh).1.le,min_le_left _ _⟩
        · norm_num [t,elapsed,hh,expiry]
      dsimp only [F]
      rw [gain_mean (w:=z) (t:=t) hzt,sub_zero,show ν.real univ = J/H from marks_total hJ hp]
      change _ ≤ a z + J*t z + G.bonus * _
      rw [hb0,zero_mul,add_zero]
      exact add_le_add le_rfl (online_step J hp _)



theorem comparison (h : G.bounded B) (h0 : G.J = 0) (hb : G.bonus = 0)
    (hJ : 0 ≤ J) {k : ℝ} (hk : 0 ≤ k)
    (hcmp : ∀ H > B, k * (G.addStream (marks J H)).P ≤ (G.addStream (marks J H)).V) :
    k * ({G with J := J} : Game).P ≤ ({G with J := J} : Game).V := by
  let R : Game := {G with J := J}
  have ht : Tendsto (fun H : ℝ => k * (exp (-(J/H)) * R.P)) atTop (𝓝 (k * R.P)) := by
    have hu := (tendsto_const_nhds (x := J)).div_atTop tendsto_id
    simpa using ((Real.continuous_exp.continuousAt.tendsto.comp hu.neg).mul_const R.P).const_mul k
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop B] with H hH
  have hp := h.1.trans_lt hH
  have h' := widen h hH.le
  exact (mul_le_mul_of_nonneg_left (prophet_lower h' h0 hJ hp) hk).trans
    ((hcmp H hH).trans (online_upper h' h0 hb hJ hp))



theorem augmented (h : positiveMarks ν B) (hBH : B ≤ H) (J : ℝ) (hp : 0 < H) :
    positiveMarks (ν + marks J H) H := by
  refine ⟨?_,ae_add_measure_iff.mpr ⟨h.2.mono fun _ hx => ⟨hx.1,hx.2.trans hBH⟩,
    (marks_pos J hp).2⟩⟩
  rw [add_apply]
  exact ENNReal.add_lt_top.mpr ⟨h.1,(marks_pos J hp).1⟩

theorem restricted_comparison {d : ℝ} (hd : 0 ≤ d) (hJ : 0 ≤ J) (hk : 0 ≤ C)
    (hν : ν univ < ⊤) (hb : ∃ B, ∀ᵐ x ∂ν, x ∈ Icc 0 B)
    (hc : ∀ {H : ℝ} {μ : Law}, d ∈ Icc 0 H → positiveMarks μ H →
      C * (restricted d μ 0).P ≤ (restricted d μ 0).V) :
    C * (restricted d ν J).P ≤ (restricted d ν J).V := by
  obtain ⟨B,hB⟩ := hb
  have hd' : d ∈ Icc 0 (max d B) := ⟨hd,le_max_left _ _⟩
  refine PS.Restricted.ignore_zero hd' hν (hB.mono fun _ hx =>
    ⟨hx.1,hx.2.trans (le_max_right _ _)⟩) hJ ?_
  intro μ hμ
  have hg := PS.Restricted.bounded hd' hμ.1 (hμ.2.mono fun _ hx => ⟨hx.1.le,hx.2⟩) (le_refl (0:ℝ))
  apply comparison (G := restricted d μ 0) hg rfl rfl hJ hk
  intro H hH
  exact hc ⟨hd,hd'.2.trans hH.le⟩ (augmented hμ hH.le J ((hd.trans hd'.2).trans_lt hH))


end Sharp.Game.Prize
