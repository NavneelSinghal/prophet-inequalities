module

public import ProphetSecretary.Proofs.Games.Refresh
public import ProphetSecretary.Proofs.Games.Pending
import Mathlib.Tactic.Linarith

/-! The distinguished offer and the upper bound cap:wait in ps/cap.tex. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

variable {E : Normal} {G : Game} {B : ℝ}

private def takeD : Policy := fun _ _ e => source e = 1

private theorem candidates_D (ha : 0 ∈ G.active) (z : ℝ × Sample) :
    G.candidates takeD z = {((z.2.1 0).1,1,(z.2.1 0).2)} := by
  ext e
  constructor
  · rintro ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,he⟩
    · have h : i = 0 := Nat.succ.inj he
      subst i; rfl
    · exact (Nat.zero_ne_one he).elim
  · rintro rfl
    exact ⟨Or.inl ⟨0,ha,rfl⟩,rfl⟩

private theorem legal_D (ha : 0 ∈ G.active) : G.Legal takeD := by
  apply legal_of_decisions
  · intro e he
    exact (measurable_snd (G.measurable_event he)).inter
      (measurableSet_eq_fun (he.snd.fst.comp measurable_snd) measurable_const)
  · refine .of_forall fun z _ => ?_
    rw [candidates_D ha]
    exact ⟨_,rfl,fun _ hb => (congrArg Prod.fst (mem_singleton_iff.mp hb)).symm.le⟩

theorem distinguished_lower (h : E.valid) :
    (∫ y, y ∂E.D) + 1/2 ≤ E.G.V := by
  obtain ⟨he,hj,_,hg,_,_,_,ha,_⟩ := h
  have := sample_prob hg
  have hd : Offer E.D := (hg.2.2.1 0 ha).1
  have : IsProbabilityMeasure E.D := hd.1
  have hplay (z : ℝ × Sample) :
      E.G.play takeD z = ((z.2.1 0).1,1,(z.2.1 0).2) := by
    change first (E.G.candidates takeD z) = _
    rw [candidates_D ha]
    exact Slots.first_eq_of_inj (injOn_singleton _ _) ⟨rfl,fun _ hb =>
      (congrArg Prod.fst (mem_singleton_iff.mp hb)).symm.le⟩
  let f := fun p : ℝ × ℝ => p.2 + p.1
  have hp := (label_marginal hg 0 ha).comp (measurePreserving_snd (μ := uniform))
  have hi : Integrable id uniform := continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : (∫ y, y ∂uniform) = 1/2 := by
    rw [uniform,← intervalIntegral.integral_of_le zero_le_one]
    norm_num [integral_id]
  have hf : (∫ p, f p ∂uniform.prod E.D) = (∫ y, y ∂E.D) + 1/2 := by
    have hu : Integrable (fun p : ℝ × ℝ => p.1) (uniform.prod E.D) := hi.comp_fst _
    have hv : Integrable (fun p : ℝ × ℝ => p.2) (uniform.prod E.D) := hd.2.2.comp_snd _
    unfold f
    rw [integral_add hv hu, integral_fun_snd (fun y => y), integral_fun_fst (fun y => y),
      probReal_univ,probReal_univ,one_smul,one_smul,hm]
  refine le_trans (le_of_eq ?_) (value_le_V hg (legal_D ha))
  have hf' : Measurable f := measurable_snd.add measurable_fst
  rw [← hf]
  change (∫ p, f p ∂uniform.prod (E.G.law 0)) = _
  rw [← integral_pull hp hf', value]
  have : IsProbabilityMeasure (E.G.law 0) := hd.1
  have ht := (measurePreserving_fst.comp hp).quasiMeasurePreserving.ae
    (show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc)
  apply integral_congr_ae
  filter_upwards [ht] with z hz
  change (z.2.1 0).1 ∈ Ioc (0:ℝ) 1 at hz
  simp [hplay,score,hj,he.1.2.1,amount,elapsed,min_eq_right hz.2,f]

private def project (E : Normal) := Pending.project E.ordinary.active

private theorem project_map (hg : E.G.bounded B) :
    MeasurePreserving (project E) E.G.sample E.ordinary.sample :=
  Pending.project_map hg (show E.ordinary.active ⊆ E.G.active from fun _ hi => hi.1)

private theorem ordinary_event (E : Normal) (p : ℝ × ℝ) (w : Sample)
    {e : Event} (he : e ∈ E.G.events (refresh 0 p w)) :
    amount e = p.2 ∨ e ∈ E.ordinary.events (project E w) := by
  rcases he with ⟨i,hi,rfl⟩|⟨a,ha,rfl⟩
  · by_cases hi' : i = 0
    · simp [amount,refresh,hi']
    · have hio : i ∈ E.ordinary.active := ⟨hi,fun hh => hi' (Nat.succ.inj hh)⟩
      exact Or.inr (Or.inl ⟨i,hio,by simp [project,Pending.project,Pending.mark,hio,refresh,hi']⟩)
  · exact Or.inr (Or.inr ⟨a,ha,rfl⟩)

theorem maximum_upper (h : E.valid) :
    (∫ w, E.G.M w ∂E.G.sample) ≤ E.G.V - (E.G.V - (∫ y, y ∂E.D)) * E.q := by
  obtain ⟨_,_,_,hg,_,_,_,ha,_⟩ := h
  have hd : Offer E.D := (hg.2.2.1 0 ha).1
  have : IsProbabilityMeasure E.D := hd.1
  have := sample_prob hg
  have hp := project_map hg
  let A := {w | E.O w = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun E.ordinary.measurable_M measurable_const
  let g := fun w => A.indicator (fun _ => (1:ℝ)) (project E w)
  have hg' : Integrable g E.G.sample := by
    have := sample_prob (bounded_without hg 1)
    have : IsProbabilityMeasure E.ordinary.sample := this
    exact hp.integrable_comp_of_integrable ((integrable_const _).indicator hm)
  have he : (∫ w, g w ∂E.G.sample) = E.q := by
    unfold g
    rw [integral_pull hp (measurable_const.indicator hm),integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  let f := fun p : ℝ × ℝ => E.G.V - p.2
  have hi : Integrable f (uniform.prod E.D) := (integrable_const _).sub (hd.2.2.comp_snd _)
  have hf : (∫ p, f p ∂uniform.prod E.D) = E.G.V - (∫ y, y ∂E.D) := by
    have hu : Integrable (fun p : ℝ × ℝ => p.2) (uniform.prod E.D) := hd.2.2.comp_snd _
    unfold f
    rw [integral_sub (integrable_const _) hu, integral_const, integral_fun_snd (fun y => y),
      probReal_univ,probReal_univ,one_smul,one_smul]
  have hr : MeasurePreserving (fun z => refresh 0 z.1 z.2)
      ((uniform.prod E.D).prod E.G.sample) E.G.sample := by
    simpa [clocks,ha,Normal.D] using refresh_map hg 0
  have hh : Integrable (fun z => f z.1 * g z.2) ((uniform.prod E.D).prod E.G.sample) :=
    hi.mul_prod hg'
  rw [← integral_pull hr E.G.measurable_M]
  calc
    _ ≤ ∫ z, E.G.V - f z.1 * g z.2 ∂(uniform.prod E.D).prod E.G.sample := by
      refine integral_mono_ae (hr.integrable_comp_of_integrable (integrable_M hg))
        ((integrable_const _).sub hh) ?_
      have ho : E.ordinary.bounded E.G.V := bounded_without hg 1
      have hwo := (hp.comp (measurePreserving_snd (μ := uniform.prod E.D))).quasiMeasurePreserving
      have hy := (measurePreserving_snd.comp
        (measurePreserving_fst (μ := uniform.prod E.D) (ν := E.G.sample))).quasiMeasurePreserving
      filter_upwards [hr.quasiMeasurePreserving.ae (M_le hg),
        hwo.ae (amounts_bounded ho),hy.ae hd.2.1] with z hz hu hy'
      change E.G.M (refresh 0 z.1 z.2) ≤ E.G.V - f z.1 * g z.2
      by_cases hw : project E z.2 ∈ A
      · rw [show g z.2 = 1 from indicator_of_mem hw _,mul_one,
          show f z.1 = E.G.V-z.1.2 from rfl,sub_sub_cancel]
        apply M_le_of_forall hy'
        intro e he
        rcases ordinary_event E _ _ he with h'|h'
        · exact h'.le
        have hbo : BddAbove (insert (0:ℝ) (amount '' E.ordinary.events (project E z.2))) := by
          refine ⟨E.G.V,?_⟩
          rintro _ (rfl|⟨a,ha,rfl⟩)
          · exact hg.1
          · exact hu _ ha
        have hm' : amount e ≤ E.O (project E z.2) := le_csSup hbo (Or.inr ⟨_,h',rfl⟩)
        exact hm'.trans ((show E.O (project E z.2) = 0 from hw).le.trans hy')
      · rw [show g z.2 = 0 from indicator_of_notMem hw _,mul_zero,sub_zero]
        exact hz
    _ = _ := by
      rw [integral_sub (integrable_const _) hh,integral_prod_mul,integral_const,
        probReal_univ,one_smul,hf,he]

theorem wait_bound (h : E.valid) (hc : 0 ≤ c) :
    E.G.V ≤ c*(1+E.G.V-E.q/2) := by
  have hp := h.1.2.2
  rw [h.2.2.2.2.1] at hp
  have hq : 0 ≤ E.q := measureReal_nonneg
  exact hp.le.trans (mul_le_mul_of_nonneg_left (by
    linarith only [maximum_upper h,mul_le_mul_of_nonneg_right (distinguished_lower h) hq]) hc)

end Sharp.PS.Moment
