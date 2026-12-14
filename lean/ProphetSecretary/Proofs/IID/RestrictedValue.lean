module

public import ProphetSecretary.Proofs.IID.TailInverse
public import ProphetSecretary.Proofs.Games.Ignore
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal Sharp.Cloud

namespace Sharp.IID

namespace Ranked

variable (I : Ranked)

theorem input : poissonInput I.d I.ν := by
  refine ⟨I.hd, ?_, measure_lt_top _ _, ?_, ?_⟩
  · rw [ν, Measure.map_apply I.measurable MeasurableSet.univ, preimage_univ]
    exact pos_of_ne_zero fun h => I.hr.ne' (by rw [← I.ranks_total, Measure.real, h]; rfl)
  · exact (ae_map_iff I.measurable.aemeasurable measurableSet_Ici).mpr
      (I.higher.mono fun _ h => I.hd.trans h.le)
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable I.measurable.aemeasurable).mpr
      I.finite

theorem prophet_int : Integrable id (I.game.sample.map I.game.M) := by
  rw [I.prophet_distribution]
  apply Integrable.add_measure
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable I.measurable.aemeasurable).mpr
      (I.weighted_integrable win_measurable win_nonneg I.win_weight_integrable)

theorem prophet_pos : 0 < I.game.P := by
  have hp : ∀ᵐ v ∂I.ranks, 0 < win v * I.x v :=
    I.higher.mono fun _ h => mul_pos (exp_pos _) (I.hd.trans_lt h)
  rw [I.prophet_value]
  apply add_pos_of_nonneg_of_pos (mul_nonneg (exp_pos _).le I.hd)
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) I.win_weight_integrable,
    measure_congr (show Function.support (fun v => win v * I.x v) =ᵐ[I.ranks] univ from
      hp.mono fun _ h => iff_true_intro h.ne')]
  exact pos_of_ne_zero fun h => I.hr.ne' (by rw [← I.ranks_total, Measure.real, h]; rfl)

end Ranked

namespace Restricted

variable {d : ℝ} {ν : Law} [IsFiniteMeasure ν]

theorem prophet_law_zero (hd : 0 ≤ d) (hν : ν (Ioi d) = 0) :
    (restricted d ν).sample.map (restricted d ν).M = Measure.dirac d := by
  apply Measure.ext_of_Iic
  intro x
  rw [M_cdf _ _ _ hd, Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with h
  · rw [indicator_of_notMem (show d ∉ Iic x from h.not_ge)]
  · have hx : d ≤ x := le_of_not_gt h
    rw [indicator_of_mem (show d ∈ Iic x from hx), Measure.real,
      measure_mono_null (Ioi_subset_Ioi hx) hν]
    simp

theorem prophet_zero (hd : 0 ≤ d) (hν : ν (Ioi d) = 0) :
    (restricted d ν).P = d := by
  let G := restricted d ν
  change 0 + (∫ w, id (G.M w) ∂G.sample) = _
  rw [zero_add, ← integral_map G.measurable_M.aemeasurable measurable_id.aestronglyMeasurable,
    prophet_law_zero hd hν, integral_dirac]
  rfl

theorem integrable_M (hd : 0 ≤ d) (hi : Integrable id ν) :
    Integrable (restricted d ν).M (restricted d ν).sample := by
  let G := restricted d ν
  apply (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
    G.measurable_M.aemeasurable).mp
  rcases eq_or_ne (ν (Ioi d)) 0 with hz | hz
  · rw [prophet_law_zero hd hz]
    exact integrable_dirac (by simp)
  have hp : 0 < ν.restrict (Ioi d) univ := by
    rw [Measure.restrict_apply_univ]
    exact pos_of_ne_zero hz
  obtain ⟨I,hd',hν⟩ := Tail.representation _ hd hp (ae_restrict_mem measurableSet_Ioi) hi.restrict
  have he : G.sample.map G.M = I.game.sample.map I.game.M := by
    apply Measure.ext_of_Iic
    intro x
    rw [Ranked.game,hd',hν,M_cdf _ _ _ hd,M_cdf _ _ _ hd]
    split_ifs with hx
    · rfl
    · rw [Measure.real, Measure.real, Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (le_of_not_gt hx))]
  rw [he]
  exact I.prophet_int

theorem score_bounds (h : poissonInput d ν) (r : Policy) :
    ∀ᵐ z ∂uniform.prod (restricted d ν).sample,
      (restricted d ν).score ((restricted d ν).play r z) ∈ Icc 0 ((restricted d ν).M z.2) := by
  let G := restricted d ν
  have ha (k : ℕ) : ∀ᵐ ω ∂G.sample, ∀ z ∈ cloud (ω.2 k), 0 ≤ z.2 :=
    (batch_proj d ν k).quasiMeasurePreserving.ae (Game.cloud_ae (ae_restrict_of_ae h.2.2.2.1))
  have hs : ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, amount e ∈ Icc 0 (G.M w) := by
    filter_upwards [ae_all_iff.mpr ha, amount_zero d ν, amounts_bdd d ν] with w hw hd hb e he
    refine ⟨?_,le_csSup hb (Or.inr ⟨e,he,rfl⟩)⟩
    rcases he with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
    · have h0 : i = 0 := hi
      subst i
      exact h.1.trans hd.ge
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      exact hw k p hk
  filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae hs] with z hz
  have he (e : Event) : G.score e = amount e := by simp [G,restricted,Game.score]
  rw [he]
  rcases G.play_mem_or_expiry r z with hr | hr
  · exact hz _ hr
  · rw [hr]
    exact ⟨le_rfl,G.M_nonneg _⟩

theorem integrable_score (h : poissonInput d ν) {r : Policy} (hr : (restricted d ν).Legal r) :
    Integrable (fun z => (restricted d ν).score ((restricted d ν).play r z))
      (uniform.prod (restricted d ν).sample) := by
  refine ((integrable_M h.1 h.2.2.2.2).comp_snd uniform).mono'
    (((restricted d ν).measurable_score.comp hr.1).aestronglyMeasurable) ?_
  filter_upwards [score_bounds h r] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
  exact hz.2

theorem value_le_P (h : poissonInput d ν) {r : Policy} (hr : (restricted d ν).Legal r) :
    (restricted d ν).value r ≤ (restricted d ν).P := by
  let G := restricted d ν
  have hu := integral_mono_ae (integrable_score h hr)
    ((integrable_M h.1 h.2.2.2.2).comp_snd uniform) ((score_bounds h r).mono fun _ hz => hz.2)
  change G.value r ≤ 0 + ∫ w, G.M w ∂G.sample
  rw [zero_add, ← Game.integral_pull (measurePreserving_snd (μ := uniform)) G.measurable_M]
  exact hu

theorem value_le_V (h : poissonInput d ν) {r : Policy} (hr : (restricted d ν).Legal r) :
    (restricted d ν).value r ≤ (restricted d ν).V := by
  refine le_csSup ⟨(restricted d ν).P,?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  exact value_le_P h hs

theorem V_le_P (h : poissonInput d ν) : (restricted d ν).V ≤ (restricted d ν).P := by
  refine csSup_le ⟨_,Game.wait,(restricted d ν).wait_legal,rfl⟩ ?_
  rintro _ ⟨s,hs,rfl⟩
  exact value_le_P h hs

/-- Take the single labelled offer regardless of the stream. -/
theorem d_le_V (h : poissonInput d ν) : d ≤ (restricted d ν).V := by
  let G := restricted d ν
  let r : Policy := fun _ _ e => source e = 1
  let label : Sample → Event := fun w => ((w.1 0).1,1,(w.1 0).2)
  have he (z : ℝ × Sample) : G.candidates r z = {label z.2} := by
    ext e
    constructor
    · rintro ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,hs⟩
      · have : i = 0 := hi
        subst i
        rfl
      · exact (Nat.zero_ne_one hs).elim
    · rintro rfl
      exact ⟨Or.inl ⟨0,rfl,rfl⟩,rfl⟩
  have hr : G.Legal r := by
    apply Game.legal_of_decisions
    · intro e hm
      simp_rw [he, mem_singleton_iff]
      exact measurableSet_eq_fun (hm.comp measurable_snd) (by unfold label; fun_prop)
    · apply Eventually.of_forall
      intro z _
      rw [he]
      exact ⟨_,rfl,by rintro _ rfl; exact le_rfl⟩
  refine le_trans (le_of_eq ?_) (value_le_V h hr)
  have hp (z : ℝ × Sample) : G.play r z = label z.2 := by
    change first (G.candidates r z) = _
    rw [he]
    have hx : ∃! e, firstIn {label z.2} e :=
      ⟨_, ⟨rfl,by rintro _ rfl; exact le_rfl⟩,fun _ hb => hb.1⟩
    rw [first, dite_eq_left hx]
    exact hx.exists.choose_spec.1
  calc
    d = ∫ _z, d ∂uniform.prod G.sample := by simp
    _ = G.value r := by
      apply integral_congr_ae
      filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
        (amount_zero d ν)] with z hz
      rw [hp]
      simpa only [G,restricted,Game.score,zero_mul,add_zero,amount,label] using hz.symm

end Restricted
end Sharp.IID
