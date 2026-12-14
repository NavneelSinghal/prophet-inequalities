module

public import ProphetSecretary.Proofs.Games.MassAfter
public import ProphetSecretary.Proofs.Games.TrialSurvival
public import ProphetSecretary.Proofs.Games.TrialContactLaw
public import ProphetSecretary.Proofs.Games.FloorCDF
public import ProphetSecretary.Proofs.Games.CutRestore
public import ProphetSecretary.Proofs.Games.SelectCompare
import Mathlib.Tactic.Ring

/-! Extra virtual expiry from a label after the distinguished arrival,
cap.tex:300–322. Resample all ordinary marks while keeping the clocks
and the distinguished offer fixed. If the other ordinary sources have
no positive offer, the virtual rule expires but the actual rule takes
the positive label at the trial time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game

variable {E : Normal} {i : ℕ}

private def combine (z : Sample × Sample) : Sample :=
  (fun k => if k = 0 then z.1.1 k else ((z.1.1 k).1,(z.2.1 k).2),z.2.2)

private theorem combine_map (h : E.valid) :
    MeasurePreserving combine (E.G.sample.prod E.ordinary.sample) E.G.sample := by
  have hb := h.2.2.2.1
  have ho : E.ordinary.bounded E.G.V := bounded_without hb 1
  have := clocks_prob hb
  have := batches_prob hb
  have := clocks_prob ho
  have := batches_prob ho
  have hl (k : ℕ) : MeasurePreserving
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => if k = 0 then p.1 else (p.1.1,p.2.2))
      ((E.G.clocks k).prod (E.ordinary.clocks k)) (E.G.clocks k) := by
    by_cases hk : k = 0
    · simp only [hk,ite_true]
      exact measurePreserving_fst
    have he : E.ordinary.clocks k = E.G.clocks k := by
      simp [clocks,Normal.ordinary,without,hk]
    rw [he]
    simp only [ite_eq_right hk]
    have := Cut.labelLaw_prob hb k
    have hm := ((measurePreserving_fst (μ:=uniform) (ν:=uniform)).prod
      (measurePreserving_snd (μ:=Cut.labelLaw E.G k) (ν:=Cut.labelLaw E.G k))).comp
      (Cut.regroup uniform (Cut.labelLaw E.G k) uniform (Cut.labelLaw E.G k))
    exact hm
  exact ((Cut.pair_map hl).prod measurePreserving_snd).comp (Cut.regroup
    (Measure.infinitePi E.G.clocks) (Measure.infinitePi E.G.batches)
    (Measure.infinitePi E.ordinary.clocks) (Measure.infinitePi E.ordinary.batches))

private def link (i : ℕ) (z : (Sample × ℝ) × (Sample × ℝ)) : Sample :=
  refresh i (z.1.2,z.2.2) (combine (z.1.1,z.2.1))

private theorem link_map (h : E.valid) (hi : i ∈ E.ordinary.active) :
    MeasurePreserving (link i) ((E.G.sample.prod uniform).prod
      (E.ordinary.sample.prod (E.G.law i))) E.G.sample := by
  have hb := h.2.2.2.1
  have ho : E.ordinary.bounded E.G.V := bounded_without hb 1
  have := sample_prob hb
  have := sample_prob ho
  have := (hb.2.2.1 i hi.1).1.1
  have mp := refresh_map hb i
  rw [show E.G.clocks i = uniform.prod (E.G.law i) by simp [clocks,hi.1]] at mp
  exact mp.comp ((Measure.measurePreserving_swap (μ:=E.G.sample)
    (ν:=uniform.prod (E.G.law i))).comp
      (((combine_map h).prod (MeasurePreserving.id _)).comp
        (Cut.regroup E.G.sample uniform E.ordinary.sample (E.G.law i))))

private theorem no_success (h : E.valid) {w q : Sample} {t : ℝ}
    (hw : E.G.H (i+1) t w) (hd : (w.1 0).1 < t)
    (ha : ∀ a ∈ E.ordinary.events q, amount a ≤ E.G.V)
    (hq : E.ordinary.rivals (i+1) q = 0) : E.G.H (i+1) 1 (combine (w,q)) := by
  let F := E.ordinary.without (i+1)
  have he : F.M q = 0 := (Prophet.rivals_eq _ _ _).symm.trans hq
  have hu : ∀ a ∈ F.events q, amount a ≤ E.G.V := fun a hm =>
    ha _ (Contact.sub_events _ _ _ hm)
  have hb := h.2.2.2.1
  have hn {a : Event} (hm : a ∈ F.events q) : amount a ≤ 0 :=
    (Cut.mem_event_le hu hb.1 hm).trans_eq he
  rintro a ⟨⟨hem,hj⟩,hp⟩
  have hp' : 0 < amount a := by
    have hs : remaining a ∈ Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    exact lt_of_le_of_lt (le_trans (add_nonneg (mul_nonneg hs.1 hb.2.1) h.1.1.2.1.ge)
      (wait_le_V (bounded_subset hb _ hs))) hp
  rcases hem with ⟨k,hk,rfl⟩|⟨p,hp0,rfl⟩
  · by_cases hk0 : k = 0
    · subst k
      let e : Event := ((w.1 0).1,1,(w.1 0).2)
      have hd' : e ∈ E.G.events w := Or.inl ⟨0,hk,rfl⟩
      have heq (k : ℕ) : ((combine (w,q)).1 k).1 = (w.1 k).1 := by
        dsimp only [combine]; split <;> rfl
      unfold optimal at hp
      rw [withheld_price] at hp
      simp only [heq] at hp
      have hh := hw e ⟨⟨hd',hj⟩,by
        change E.G.price _ e < amount e
        rw [withheld_price]
        simpa only [combine,ite_true] using hp⟩
      exact False.elim (hd.not_ge hh)
    have hk' : k ∈ F.active := ⟨⟨hk,fun he => hk0 (Nat.succ.inj he)⟩,
      hj.resolve_left (Nat.succ_ne_zero _)⟩
    have hm := hn (a:=((q.1 k).1,k+1,(q.1 k).2)) (.inl ⟨k,hk',rfl⟩)
    exact False.elim (hm.not_gt (by simpa [combine,hk0,amount] using hp'))
  · exact False.elim ((hn (.inr ⟨p,hp0,rfl⟩)).not_gt hp')

private theorem extra (h : E.valid) (hi : i ∈ E.ordinary.active)
    {w q : Sample} {x t : ℝ} (ht : t ∈ Ioc 0 1)
    (hw : E.G.H (i+1) t w) (hv : E.G.W (i+1) t w < E.a)
    (hd : (w.1 0).1 < t) (ha : ∀ a ∈ E.ordinary.events q, amount a ≤ E.G.V)
    (hq : E.ordinary.rivals (i+1) q = 0) (hx : E.a ≤ x)
    (hinj : (E.G.events (link i ((w,t),(q,x)))).InjOn Prod.fst) :
    E.G.H (i+1) 1 (link i ((w,t),(q,x))) ∧ E.G.picked (link i ((w,t),(q,x))) ≠ expiry := by
  let r := combine (w,q)
  have he : E.G.H (i+1) 1 r := no_success h hw hd ha hq
  have hf := Cal.Label.fresh_events hi.1 x t r
  constructor
  · have hh : {b ∈ E.G.events (refresh i (t,x) r) | i+1 = 0 ∨ source b ≠ i+1} =
        {b ∈ E.G.events r | i+1 = 0 ∨ source b ≠ i+1} := by
      rw [hf]
      ext b
      constructor
      · rintro ⟨hb,hj⟩
        exact hb.resolve_left (by rintro rfl; simp [source] at hj)
      exact fun hh => ⟨Or.inr hh,hh.2⟩
    change E.G.H (i+1) 1 (refresh i (t,x) r)
    rw [H,hh]
    exact he
  have ht' : E.G.H (i+1) t r := fun a hh => ht.2.trans (he a hh)
  have hv' : E.G.W (i+1) t r < x := by
    have hc (k : ℕ) : (r.1 k).1 = (w.1 k).1 := by
      dsimp only [r,combine]
      split <;> rfl
    simp only [W,pending,hc]
    exact hv.trans_le hx
  have hn : (t,i+1,x) ∉ {b ∈ E.G.events r | i+1 = 0 ∨ source b ≠ i+1} := by
    simp [source]
  have hp : E.G.picked (link i ((w,t),(q,x))) = (t,i+1,x) :=
    (Cal.picked_insert E.G ht hf hn hinj).mpr ⟨ht',hv'⟩
  rw [hp]
  simp [expiry]

private theorem factor (h : E.valid) (hi : i ∈ E.ordinary.active) :
    E.qExcept (i+1) - E.q = E.qExcept (i+1) * (E.G.law i).real (Ioi 0) := by
  have ho : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have := (ho.2.2.1 i hi).1.1
  have hc := Floor.cdf_eq ho hi (b:=0)
  rw [show (fun w => E.ordinary.M w ≤ 0) = (fun w => E.O w = 0) from
    funext fun w => propext ⟨fun h => le_antisymm h (E.ordinary.M_nonneg w),le_of_eq⟩,
    show (fun w => E.ordinary.rivals (i+1) w ≤ 0) = (fun w => E.ordinary.rivals (i+1) w = 0)
      from funext fun w => propext ⟨fun h => le_antisymm h (Prophet.rivals_nonneg _ _ _),le_of_eq⟩,
    ← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi] at hc
  change E.q = (1 - (E.G.law i).real (Ioi 0)) * E.qExcept (i+1) at hc
  rw [hc]
  ring

private theorem extra_bound (h : E.valid) (hi : i ∈ E.ordinary.active) :
    (E.qExcept (i+1) - E.q) * after E (i+1) ≤ E.G.sample.real
      {w | E.G.H (i+1) 1 w ∧ E.G.picked w ≠ expiry} := by
  have hb := h.2.2.2.1
  have ho : E.ordinary.bounded E.G.V := bounded_without hb 1
  have := sample_prob hb
  have := sample_prob ho
  have := (hb.2.2.1 i hi.1).1.1
  have hx : ∀ᵐ x ∂E.G.law i, 0 < x → E.a ≤ x :=
    (Cal.support_ae _).mono fun _ hs hp => Contact.lower h (Or.inr ⟨i,hi,rfl⟩) hp hs
  have mp := link_map h hi
  rw [factor h hi,after_eq h,mul_comm,Normal.qExcept,prob,prob,
    ← measureReal_prod_prod,← measureReal_prod_prod]
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    (le_trans (measure_mono_ae ?_) (mp.measure_preimage_le _))
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [mp.quasiMeasurePreserving.ae (times_distinct hb),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae ht),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      (amounts_bounded ho)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hx)]
    with z hz ht' ha hx' he
  exact extra h hi ht' he.1.1 he.1.2.1 he.1.2.2 ha he.2.1 (hx' he.2.2) hz

theorem expiry {E : Normal} {j : ℕ} (h : E.valid) (hj : j ∈ E.ordinary.indices) :
    1-c + (E.qExcept j - E.q) * after E j ≤ E.G.α j := by
  have hb := h.2.2.2.1

  have hc : E.G.calibrated := h.2.2.2.2.2.1
  have hu : 0 ≤ E.G.bonus := h.1.1.2.1.ge
  rw [← hc.2.2.2.2.2.1]
  rcases hj with rfl|⟨i,hi,rfl⟩
  · have he : E.qExcept 0 = E.q := by
      rw [Normal.qExcept,show E.ordinary.rivals 0 = E.ordinary.M by funext w; simp [rivals,M]]
      rfl
    rw [he,sub_self,zero_mul,add_zero]
    exact Survival.expiry_le hb h.2.2.1 hu 0
  have := sample_prob hb
  have hm : Measurable E.G.picked :=
    (Cut.legal_opt hb h.1.1.2.1 h.1.2.1).1.comp (measurable_const.prodMk measurable_id)
  let A := {w | E.G.picked w = Sharp.expiry}
  let B := {w | E.G.H (i+1) 1 w ∧ E.G.picked w ≠ Sharp.expiry}
  have ha : MeasurableSet A := measurableSet_eq_fun hm measurable_const
  have hd : Disjoint A B := disjoint_left.mpr fun _ hA hB => hB.2 hA
  refine (add_le_add le_rfl (extra_bound h hi)).trans ?_
  change E.G.sample.real A + E.G.sample.real B ≤ _
  rw [← measureReal_union' hd ha]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Survival.reaches hb h.2.2.1 hu] with w hw he
  exact he.elim (fun hA => Select.H_le h.1 (i+1) (Or.inr ⟨i,hi.1,rfl⟩) w 1 (hw hA))
    (fun hB => hB.1)

end Sharp.PS.Mass
