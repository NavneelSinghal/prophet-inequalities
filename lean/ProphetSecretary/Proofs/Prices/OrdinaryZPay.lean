module

public import ProphetSecretary.Proofs.Prices.OrdinaryZField
public import ProphetSecretary.Proofs.Prices.OrdinaryZLimit
import all ProphetSecretary.Proofs.Prices.OrdinaryZLimit
import all ProphetSecretary.Proofs.Games.TrialPayLimit
import all ProphetSecretary.Proofs.Games.TrialBridge

/-! Identify the test-clock payment with A minus Z times the probability
of taking the offer after D, as in ran.tex:983–987. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.OrdinaryZ
open PS PS.Flow PS.Trial PS.Next

variable {E : Normal} {G : Game} {B Z s : ℝ} {S : State} {j : ℕ}

theorem sample_test (h : regular G B) (S : State) (s : ℝ) {p f : Trial.Field}
    (hp : ∀ T, Measurable (p T)) (hf : ∀ T, Measurable (f T)) :
    (∫ w, test p f S s (offers G w) ∂Next.law G) =
      ∫ w, test p f S s (G.events w) ∂G.sample := by
  obtain ⟨ρ,_,h₁,h₂,heq⟩ := law_coupling h.1 h.2.2.2.1
  have hm : Measurable (fun w => test p f S s (G.events w)) := by
    unfold test
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (reward_meas G S s hp hf measurable_fst measurable_snd).stronglyMeasurable
  rw [← Game.integral_pull h₂ (obs_test G S s hp hf),← Game.integral_pull h₁ hm]
  exact integral_congr_ae (heq.mono fun _ hw => congrArg (test p f S s) hw.symm)

private theorem full_test (h : regular E.G B) (hS : (S : Set ℕ) = (E.G.without j).active)
    (Z : ℝ) :
    Trial.value E.G (Trial.price E.G j) (charge E Z) S 1 =
      ∫ w, test (Trial.price E.G j) (charge E Z) S 1 (others E.G j w) ∂E.G.sample := by
  let L := E.G.without j
  have hs : (E.G.without j).active ⊆ E.G.active := fun _ hi => hi.1
  have he : E.G.subset S 1 = L := by
    simp only [Game.subset,hS,inter_eq_self_of_subset_right hs,ENNReal.ofReal_one,
      one_smul,one_mul]
    rfl
  have hl : regular L B := ⟨Game.bounded_without h.1 j,h.2⟩
  have hp := fun T => (Trial.continuous_price h j T).measurable
  have hm : Measurable (fun w =>
      test (Trial.price E.G j) (charge E Z) S 1 (L.events w)) := by
    unfold test
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (reward_meas L S 1 hp (charge_meas h Z) measurable_fst measurable_snd).stronglyMeasurable
  have mp : MeasurePreserving (Game.Pending.project L.active) E.G.sample L.sample :=
    Game.Pending.project_map h.1 hs
  rw [Trial.value,one_mul,expTest,he,sample_test hl S 1 hp (charge_meas h Z),
    ← Game.integral_pull mp hm]
  exact integral_congr_ae (.of_forall fun w =>
    congrArg (test (Trial.price E.G j) (charge E Z) S 1)
      (project_events (R := E.G) (G := E.G) rfl j w))

theorem full_value (h : regular E.G B) (hS : (S : Set ℕ) = (E.G.without j).active)
    (h₀ : 0 ∈ S) (Z : ℝ) :
    Trial.value E.G (Trial.price E.G j) (charge E Z) S 1 =
      E.G.A j E.a - Z * Mass.after E j := by
  have := Game.sample_prob h.1
  let g (x : ℝ) := pos (E.a-x)
  have hc : Continuous g := (continuous_const.sub continuous_id).max continuous_const
  have hi : Integrable (trialReward E.G E.G j g) (E.G.sample.prod uniform) := by
    refine Integrable.of_bound (trialReward_meas j h.1 h.2.1 h.1 h.2.1 hc).aestronglyMeasurable
      |E.a| (.of_forall fun z => ?_)
    rw [trialReward,Real.norm_eq_abs]
    split
    · have hp := Game.W_nonneg h.1 h.2.1 j z.1
        (show max 0 (min 1 z.2) ∈ Icc (0:ℝ) 1 from
          ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
      simp only [g,pos,abs_of_nonneg (le_max_right _ (0:ℝ))]
      exact max_le ((sub_le_self _ hp).trans (le_abs_self _)) (abs_nonneg _)
    · simp
  have hm := accepts_meas (E := E) h.1 h.2.1 j
  have hh : Integrable (fun z => Z * (accepts E j).indicator 1 z)
      (E.G.sample.prod uniform) := ((integrable_const (1:ℝ)).indicator hm).const_mul Z
  rw [full_test h hS,A_eq,Trial.pay_eq,← integral_prod _ hi,after_eq h.1 h.2.1,
    ← integral_indicator_one hm,← integral_const_mul,← integral_sub hi hh,
    integral_prod _ (hi.sub' hh)]
  apply integral_congr_ae
  filter_upwards with w
  have hne : ∀ᵐ t ∂uniform, ∀ i, t ≠ (w.1 i).1 := by
    refine ae_all_iff.mpr fun i => ?_
    simp only [ae_iff,ne_eq,not_not]
    unfold uniform
    exact measure_singleton _
  apply integral_congr_ae
  filter_upwards [hne,show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hs : (seen S (others E.G j w) t : Set ℕ) = (E.G.without j).pending w t := by
    ext i
    rw [Finset.mem_coe,seen_iff hS,Game.pending,Game.without]
    exact and_congr_right fun _ => ⟨fun h => h.lt_of_ne (ht i),le_of_lt⟩
  have hd : 0 ∉ seen S (others E.G j w) t ↔ (w.1 0).1 < t := by
    have hu := hS ▸ (show 0 ∈ (S:Set ℕ) from h₀)
    change 0 ∈ E.G.active ∧ 0 + 1 ≠ j at hu
    rw [seen_iff hS,and_iff_right hu,not_le]
  simp only [Trial.reward,alive_iff hS,charge,Trial.price,plus,one_mul,
    min_eq_right (sub_le_self 1 ht'.1.le),max_eq_right (sub_nonneg.mpr ht'.2),hs,hd,
    trialReward,accepts,Game.W_clamp _ _ _ (Ioc_subset_Icc_self ht'),g]
  by_cases hw : E.G.H j t w <;> simp [hw,ind,indicator,Game.W,
    min_eq_right ht'.2,max_eq_right ht'.1.le]

end Sharp.Prices.OrdinaryZ
