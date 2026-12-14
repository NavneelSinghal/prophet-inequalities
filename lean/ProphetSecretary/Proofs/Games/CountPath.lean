module

public import ProphetSecretary.Proofs.Games.CountEvents
public import ProphetSecretary.Proofs.Games.Shift
import Mathlib.Tactic.Linarith

/-! The pathwise estimate in at:wait for the rule that saves the last u
units of time for offers above x. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Late
open Game

variable {G : Game} {B x y u : ℝ} {w : Sample}

theorem first_cases {E : Set Event} (hf : E.Finite) (hi : E.InjOn Prod.fst) :
    (E = ∅ ∧ first E = expiry) ∨ firstIn E (first E) := by
  by_cases hn : E.Nonempty
  · obtain ⟨e,he,ht⟩ := exists_min_image _ Prod.fst hf hn
    have hu : firstIn E e := ⟨he,ht⟩
    exact Or.inr ((Slots.first_eq_of_inj hi hu).symm ▸ hu)
  · have hh := not_nonempty_iff_eq_empty.mp hn
    exact Or.inl ⟨hh,by simp [hh,first,firstIn]⟩

theorem path (r : Policy) (z : ℝ) (hx : 0 < x) (hxy : x < y) (hu : u ∈ Ioo 0 1)
    (hj : 0 ≤ G.J) (hb : G.bonus = 0) (hB : 0 ≤ B)
    (hf : (G.events w).Finite) (hi : (G.events w).InjOn Prod.fst)
    (hn : ∀ e ∈ G.events w, source e ≠ 0)
    (hmax : ∀ e ∈ G.events w, amount e ≤ B) :
    (shift G y).score ((shift G y).play r (z,sampleAt y w)) + x*ind (has G x u w) ≤
      G.score (G.play (rule x y u r) (z,w)) + u*G.J + B*ind (has G y u w) := by
  let T := eligible r z (report y '' G.events w)
  let A := eligible (rule x y u r) z (G.events w)
  let a := first A
  let t := first T
  have hi' : T.InjOn Prod.fst := by
    rintro _ ⟨⟨a,ha,rfl⟩,_⟩ _ ⟨⟨b,hb,rfl⟩,_⟩ h
    exact congrArg (report y) (hi ha hb h)
  have he (e : Event) : e ∈ A ↔ e ∈ G.events w ∧
      ((e.1 ≤ 1-u ∧ y < amount e ∧ firstIn T (report y e)) ∨
       (1-u < e.1 ∧ x < amount e)) := by
    rw [show A = _ from rfl,mem_rule,mem_earliest]
  have hplay : (shift G y).play r (z,sampleAt y w) = t := by
    rw [play,shift_events]
  have hv : G.play (rule x y u r) (z,w) = a := rfl
  have hge : 0 ≤ B * ind (has G y u w) := by unfold ind; split <;> simp [hB]
  rw [hplay,hv,score,score,show (shift G y).bonus = 0 from hb,show (shift G y).J = G.J from rfl,
    hb,zero_mul,zero_mul,add_zero,add_zero]
  by_cases early : ∃ e ∈ G.events w, e.1 ≤ 1-u ∧ y < amount e ∧ firstIn T (report y e)
  · obtain ⟨e,hem,ht,hy,het⟩ := early
    have ha : firstIn A e := by
      refine ⟨(he e).mpr ⟨hem, Or.inl ⟨ht,hy,het⟩⟩,?_⟩
      intro b hba
      rcases ((he b).mp hba).2 with ⟨_,_,hb'⟩|⟨hl,_⟩
      · exact het.2 (report y b) hb'.1
      · exact ht.trans hl.le
    have hae : a = e := Slots.first_eq_of_inj (E:=A) (hi.mono fun _ h => h.1) ha
    have hte : t = report y e := Slots.first_eq_of_inj hi' het
    have hm : amount t = amount e - y := by
      rw [hte]
      simp only [report,amount,ite_eq_right (hn e hem),lowerBy]
      exact max_eq_left (sub_nonneg.mpr hy.le)
    have ht' : elapsed t = elapsed e := by rw [hte];rfl
    have hx' : x * ind (has G x u w) ≤ x := by unfold ind;split <;> simp [hx.le]
    rw [hm,ht',hae]
    linarith only [hx',hxy,hge,mul_nonneg hu.1.le hj]
  have hlate : (a = expiry ∧ ¬has G x u w) ∨ (1-u < a.1 ∧ x < amount a) := by
    have hf' : A.Finite := hf.subset (fun _ h => h.1)
    rcases first_cases hf' (hi.mono fun _ h => h.1) with ⟨h0,ha⟩|ha
    · refine Or.inl ⟨ha,?_⟩
      rintro ⟨e,hem,ht,hy⟩
      exact (show e ∉ A by simp [h0]) ((he e).mpr ⟨hem,Or.inr ⟨ht,hy⟩⟩)
    · obtain ⟨hea,hr⟩ := (he a).mp ha.1
      exact Or.inr (hr.resolve_left (fun h => early ⟨a,hea,h⟩))
  have htime : 1-u ≤ elapsed a := by
    apply le_min (sub_le_self _ hu.1.le)
    rcases hlate with ⟨ha,_⟩|hl
    · rw [ha]; change 1-u ≤ 2;linarith [hu.1]
    · exact hl.1.le
  have hg : x * ind (has G x u w) ≤ amount a := by
    rcases hlate with ⟨ha,hn'⟩|hl
    · simp [ind,hn',ha,expiry,amount]
    · unfold ind;split <;> simp [hl.2.le,(hx.trans hl.2).le]
  have htamt : amount t ≤ B * ind (has G y u w) := by
    have hf' : T.Finite := (hf.image _).subset (fun _ h => h.1)
    rcases first_cases hf' hi' with ⟨_,ht⟩|ht
    · rw [show t = expiry from ht]
      exact hge
    · obtain ⟨e,hem,het⟩ := ht.1.1
      have hte : t = report y e := het.symm
      rw [hte]
      simp only [report,amount,ite_eq_right (hn e hem),lowerBy]
      apply max_le _ hge
      by_cases hy : y < amount e
      · have he' : firstIn T (report y e) := hte ▸ (show firstIn T t from ht)
        have hl : 1-u < e.1 := lt_of_not_ge (fun h => early ⟨e,hem,h,hy,he'⟩)
        rw [ind,ite_eq_left (show has G y u w from ⟨e,hem,hl,hy⟩),mul_one]
        exact (sub_le_self _ (hx.trans hxy).le).trans (hmax e hem)
      · exact (sub_nonpos.mpr (not_lt.mp hy)).trans hge
  have ht' : elapsed t ≤ elapsed a + u := by linarith only [htime,show elapsed t ≤ 1 from min_le_left _ _]
  linarith only [mul_le_mul_of_nonneg_left ht' hj,hg,htamt]


theorem ind_mean (G : Game) [IsProbabilityMeasure G.sample] (x u : ℝ) :
    (∫ z, ind (has G x u z.2) ∂uniform.prod G.sample) =
      G.sample.real {w | has G x u w} := by
  let S := {w | has G x u w}
  have hm : MeasurableSet S := measurable G x u
  change (∫ z, S.indicator (fun _ => (1:ℝ)) z.2 ∂uniform.prod G.sample) = _
  rw [integral_pull measurePreserving_snd (measurable_const.indicator hm),
    integral_indicator hm, setIntegral_const,smul_eq_mul,mul_one]

theorem ind_int (h : G.bounded B) (x u : ℝ) :
    Integrable (fun z => ind (has G x u z.2)) (uniform.prod G.sample) := by
  have := sample_prob h
  exact measurePreserving_snd.integrable_comp_of_integrable
    ((integrable_const (1:ℝ)).indicator (measurable G x u))

theorem average (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0)
    (hb : G.bonus = 0) (hx : 0 < x) (hxy : x < y) (hu : u ∈ Ioo 0 1) :
    (shift G y).V + x * G.sample.real {w | has G x u w} ≤
      G.V + u*G.J + B * G.sample.real {w | has G y u w} := by
  have := sample_prob h
  have hy := (hx.trans hxy).le
  have hs := shift_bounded h hf hy
  have hp := (MeasurePreserving.id uniform).prod (shift_map h hy)
  have he := measurePreserving_snd (μ := uniform) (ν := G.sample)
  apply le_sub_iff_add_le.mp
  refine csSup_le ⟨_,wait,(shift G y).wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hl := legal_rule h hf hν hy hr x u
  apply le_sub_iff_add_le.mpr
  apply le_trans _ (add_le_add (add_le_add (value_le_V h hl) le_rfl) le_rfl)
  let f := fun z => (shift G y).score ((shift G y).play r z)
  have hm : Measurable f := (shift G y).measurable_score.comp hr.1
  have hi := hp.integrable_comp_of_integrable (integrable_score hs hr)
  have hh := integrable_score h hl
  have hj : (∫ _ : ℝ × Sample, u*G.J ∂uniform.prod G.sample) = u*G.J := by simp
  change (∫ z, f z ∂uniform.prod (shift G y).sample) + _ ≤ _ + _ + _
  rw [← integral_pull hp hm,← ind_mean,← ind_mean,← integral_const_mul,← integral_const_mul]
  have h1 := (ind_int h x u).const_mul x
  have h2 := (ind_int h y u).const_mul B
  have hh' := integral_add hh (integrable_const (u*G.J))
  rw [hj] at hh'
  unfold value
  have hw : Integrable (fun z => G.score (G.play (rule x y u r) z) + u*G.J)
      (uniform.prod G.sample) := hh.add (integrable_const _)
  have hw' : Integrable (fun z => f (Prod.map id (sampleAt y) z)) (uniform.prod G.sample) := hi
  rw [← hh',← integral_add hw h2,← integral_add hw' h1]
  refine integral_mono_ae (hw'.add h1) (hw.add h2) ?_
  filter_upwards [he.quasiMeasurePreserving.ae (times_distinct h),
    he.quasiMeasurePreserving.ae (finite_events h hf hν),
    he.quasiMeasurePreserving.ae (Clocks.empty_stream h hν),
    he.quasiMeasurePreserving.ae (amounts_bounded h)] with z hi hf' hz hu'
  have hn : ∀ e ∈ G.events z.2, source e ≠ 0 := by
    rintro e (⟨i,_,rfl⟩|⟨p,hp,rfl⟩)
    · exact Nat.succ_ne_zero _
    · simp [hz] at hp
  exact path r z.1 hx hxy hu h.2.1 hb h.1 hf' hi hn hu'

theorem wait_bound (hall : ∀ F : Game, F.Enlarged → c * F.P ≤ F.V)
    (h : G.bounded 1) (hf : G.active.Finite) (hν : G.ν = 0) (hb : G.bonus = 0)
    (hx : 0 < x) (hxy : x < y) (hu : u ∈ Ioo 0 1) :
    x*(1-exp (-u*G.count x))+c*(G.P-y)-u*(G.J+G.count y) ≤ G.V := by
  have hy := hx.trans hxy
  have he : (shift G y).Enlarged := ⟨⟨_,shift_bounded h hf hy.le⟩,hb,by simp [shift,hν]⟩
  have hc : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 1/2) Finite.half_c
  have hr := (mul_le_mul_of_nonneg_left (shift_P h hf hy.le) hc).trans (hall _ he)
  have hw := average h hf hν hb hx hxy hu
  linarith only [hw,hr,mul_le_mul_of_nonneg_left (lower h hf hν hx hu) hx.le,upper h hf hν hy hu]


end Sharp.PS.Late
