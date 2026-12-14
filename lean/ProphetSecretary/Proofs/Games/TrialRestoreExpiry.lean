module

import all ProphetSecretary.Proofs.Games.TrialBridge
public import ProphetSecretary.Proofs.Games.TrialSurvival
public import ProphetSecretary.Proofs.Games.FirstWaitBase
public import ProphetSecretary.Proofs.Games.FirstReachLaw
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Restore
open Game Trial Flow Next

variable {R : Game} {A : State} {B z : ℝ}

/-- The trial clock sees precisely the observations before its own time.
On an expiry path the player survives all the way to one. -/
private theorem before_pick (h : R.bounded B) (hf : R.finiteCount) (hb : R.bonus = 0)
    (hA : (A : Set ℕ) = R.active) :
    ∀ᵐ w ∂R.sample, ∀ t ≤ (1:ℝ),
      Trial.alive (Trial.price R 0) A 1 (R.events w) t ↔ t ≤ elapsed (R.picked w) := by
  have ha : (A : Set ℕ) = (R.without 0).active := by simp [Game.without,hA]
  filter_upwards [Survival.reaches h hf hb.ge] with w hw t ht
  have he : Trial.others R 0 w = R.events w := by simp [Trial.others]
  have hi := Trial.alive_iff ha w t
  rw [he] at hi
  rw [hi]
  by_cases hx : R.picked w = expiry
  · rw [hx]
    have h₁ : t ≤ elapsed expiry := by simpa [elapsed,expiry] using ht
    exact iff_of_true (fun a ha => ht.trans (hw hx a ha)) h₁
  · have hs : firstIn (eligible R.optimal 0 (R.events w)) (R.picked w) := by
      unfold Game.picked Game.play first at hx ⊢
      split_ifs at hx ⊢ with hu
      · exact hu.exists.choose_spec
      · contradiction
    simp only [Game.H,true_or,sep_true]
    exact ⟨fun h => le_min ht (h _ hs.1),
      fun h a ha => (h.trans (min_le_right _ _)).trans (hs.2 a ha)⟩

private theorem unit_elapsed (h : R.bounded B) :
    ∀ᵐ w ∂R.sample, elapsed (R.picked w) ∈ Icc (0:ℝ) 1 := by
  filter_upwards [times_ae h] with w hw
  refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
  rcases R.play_mem_or_expiry R.optimal (0,w) with he | he
  · exact (hw _ he).1.le
  · change R.picked w = expiry at he
    rw [he]
    norm_num [expiry]

/-- At time t the polynomial reward is z(n+1)t^n. Its integral up
to stopping is z times the (n+1)-st power of elapsed time. -/
private theorem test_power (h : R.bounded B) (hf : R.finiteCount) (hb : R.bonus = 0)
    (hA : (A : Set ℕ) = R.active) (z : ℝ) (n : ℕ) :
    ∀ᵐ w ∂R.sample, Trial.test (Trial.price R 0)
      (fun _ s => z*((n:ℝ)+1)*(1-s)^n) A 1 (R.events w) = z * elapsed (R.picked w)^(n+1) := by
  filter_upwards [before_pick h hf hb hA, unit_elapsed h] with w hw ht
  let a := elapsed (R.picked w)
  let f (t : ℝ) := z*((n:ℝ)+1)*t^n
  have he : uniform.restrict (Iic a) = volume.restrict (Ioc 0 a) := by
    rw [uniform,Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  unfold Trial.test
  calc
    _ = ∫ t, (Iic a).indicator f t ∂uniform := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
        ae_restrict_mem measurableSet_Ioc] with t htt
      simp only [Trial.reward,hw t htt.2,one_mul,sub_sub_cancel,
        Set.indicator,mem_Iic,a,f]
    _ = ∫ t in (0:ℝ)..a, f t := by
      rw [integral_indicator measurableSet_Iic,he,intervalIntegral.integral_of_le ht.1]
    _ = z * a^(n+1) := by
      unfold f
      rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]
      field_simp

theorem expiry_power (h : R.finiteUnit) (z : ℝ)
    (hA : (A : Set ℕ) = R.active) (n : ℕ) :
    Trial.value R (Trial.price R 0) (fun _ s => z * ((n:ℝ)+1) * (1-s)^n) A 1 =
      ∫ w, z * elapsed (R.picked w)^(n+1) ∂R.sample := by
  obtain ⟨B,hb⟩ := h.1.1
  obtain ⟨hν,hs⟩ := First.stream_pos h
  have hr : regular R B :=
    ⟨hb,h.1.2.1,by rw [h.2.1]; exact zero_lt_one,hν,
      (hs.and hb.2.2.2.1).mono fun _ hy => ⟨hy.1,hy.2.2⟩⟩
  have he : R.subset A 1 = R := by
    simp only [Game.subset,hA,inter_self,ENNReal.ofReal_one,one_smul,one_mul]
  let f : Trial.Field := fun _ s => z*((n:ℝ)+1)*(1-s)^n
  have hp : ∀ S, Measurable (Trial.price R 0 S) := fun S => Trial.meas_v hr (Trial.plus 0 S)
  have hq : ∀ S, Measurable (f S) := by intro S; unfold f; fun_prop
  have hm : Measurable (fun w => Trial.test (Trial.price R 0) f A 1 (R.events w)) := by
    unfold Trial.test
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (Trial.reward_meas R A 1 hp hq measurable_fst measurable_snd).stronglyMeasurable
  obtain ⟨ρ,_,h₁,h₂,heq⟩ := law_coupling hb hν
  rw [Trial.value,one_mul,Trial.expTest,he,← Game.integral_pull h₂ (Trial.obs_test R A 1 hp hq)]
  refine Eq.trans ?_ ((Game.integral_pull h₁ hm).trans ?_)
  · exact integral_congr_ae (heq.mono fun w hw =>
      congrArg (Trial.test (Trial.price R 0) f A 1) hw.symm)
  exact integral_congr_ae (test_power hb h.2.2 h.1.2.1 hA z n)

/-- Only expiry paths have elapsed time one, since all actual clocks
are strictly less than one almost surely. -/
theorem expiry_limit (h : R.finiteUnit) {z : ℝ} (hz : 0 ≤ z)
    (hA : (A : Set ℕ) = R.active) :
    Tendsto (fun n : ℕ => Trial.value R (Trial.price R 0)
      (fun _ s => z * ((n:ℝ)+1) * (1-s)^n) A 1) atTop (𝓝 (z * R.expiryProb)) := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have hp : Measurable R.picked :=
    (Cut.legal_opt hb h.1.2.1 (by rw [h.2.1]; exact zero_lt_one)).1.comp
      (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun w => elapsed (R.picked w)) := measurable_const.min hp.fst
  let E := {w | R.picked w = expiry}
  have hm : MeasurableSet E := measurableSet_eq_fun hp measurable_const
  have he : (∫ w, E.indicator (fun _ => z) w ∂R.sample) = z * R.expiryProb := by
    rw [integral_indicator_const z hm,smul_eq_mul,mul_comm]
    rfl
  simp_rw [expiry_power h z hA]
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => z)
  · intro n
    exact (measurable_const.mul (ht.pow_const (n+1))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [unit_elapsed hb] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hz (pow_nonneg hw.1 _))]
    exact mul_le_of_le_one_right hz (pow_le_one₀ hw.1 hw.2)
  · filter_upwards [unit_elapsed hb,First.times_lt_one hb] with w hw hu
    by_cases hw' : w ∈ E
    · rw [indicator_of_mem hw']
      change R.picked w = expiry at hw'
      simp [hw',elapsed,expiry]
    · rw [indicator_of_notMem hw']
      have hm : R.picked w ∈ R.events w :=
        (R.play_mem_or_expiry R.optimal (0,w)).resolve_right hw'
      have hl := lt_of_le_of_lt (min_le_right 1 _) (hu _ hm)
      have := tendsto_pow_atTop_nhds_zero_of_lt_one hw.1 hl
      simpa only [Function.comp_def,mul_zero] using
        (this.comp (tendsto_add_atTop_nat 1)).const_mul z

end Sharp.PS.Restore
