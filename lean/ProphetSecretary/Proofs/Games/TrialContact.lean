module

public import ProphetSecretary.Proofs.Games.TrialContactSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contact with the lower endpoint of the ordinary support, ps/contact.tex. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS
open Game

namespace Contact
variable {E : Normal} {j : ℕ} {x : ℝ}

private theorem positive (h : E.valid) : 0 < c := by
  have hp : 0 < E.G.P :=
    add_pos_of_pos_of_nonneg h.1.2.1 (integral_nonneg (M_nonneg E.G))
  have hv := wait_le_V h.2.2.2.1
  rw [h.1.1.2.1,add_zero,h.1.2.2] at hv
  exact pos_of_mul_pos_left (h.1.2.1.trans_le hv) hp.le

private def target (E : Normal) (j : ℕ) := c * (E.p * E.qExcept j)

private theorem excess_bounds (h : E.valid) (hj : j ∈ E.ordinary.indices) (hx : E.a ≤ x) :
    E.G.excess j x ∈ Icc ((E.a-E.d)*(E.p*E.qExcept j))
      ((x-E.d)*prob E.G.sample (fun w => E.G.rivals j w < x)) := by
  have := sample_prob h.2.2.2.1
  have hd : E.d < E.a := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu := sub_nonneg.mpr (hd.le.trans hx)
  let S := {w | E.G.rivals j w ≤ E.d}
  let T := {w | E.G.rivals j w < x}
  have hs : MeasurableSet S := measurableSet_le (rivals_meas _ _) measurable_const
  have ht : MeasurableSet T := measurableSet_lt (rivals_meas _ _) measurable_const
  have hi : Integrable (fun w => pos (x-E.G.rivals j w)) E.G.sample := by
    refine Integrable.of_bound ((measurable_const.sub (rivals_meas _ _)).max
      measurable_const).aestronglyMeasurable (x-E.d) ?_
    filter_upwards [rivals_le h hj] with w hw
    rw [pos,norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_sub_left hw _) hu
  rw [← factor h hj]
  change _ ∈ Icc ((E.a-E.d)*E.G.sample.real S) ((x-E.d)*E.G.sample.real T)
  rw [mul_comm,mul_comm (x-E.d),← smul_eq_mul,← smul_eq_mul,
    ← setIntegral_const,← setIntegral_const,← integral_indicator hs,← integral_indicator ht]
  constructor
  · apply integral_mono_ae ((integrable_const _).indicator hs) hi
    filter_upwards with w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      exact (sub_le_sub hx hw).trans (le_max_left _ _)
    · rw [indicator_of_notMem hw]
      exact le_max_right _ _
  · apply integral_mono_ae hi ((integrable_const _).indicator ht)
    filter_upwards [rivals_le h hj] with w hw
    by_cases hw' : w ∈ T
    · rw [indicator_of_mem hw']
      exact max_le (sub_le_sub_left hw _) hu
    · rw [indicator_of_notMem hw']
      exact max_le (sub_nonpos.mpr (le_of_not_gt hw')) le_rfl

private theorem estimates (h : E.valid) (hj : j ∈ E.ordinary.indices)
    (hx : 0 < x) (hs : supports (E.G.marks j) x) :
    E.G.R j x = c * prob E.G.sample (fun w => E.G.rivals j w < x) ∧
    c * (E.p * E.q) ≤ target E j ∧ target E j ≤ E.G.R j x ∧
    (E.a-E.d)*target E j ≤ E.G.A j x ∧ E.G.A j x ≤ (x-E.d)*E.G.R j x := by
  have := sample_prob h.2.2.2.1
  have hc := (positive h).le
  have ha := lower h hj hx hs
  have hd : E.d < E.a := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcal := h.2.2.2.2.2.1
  have hr := (hcal.2.2.1 j (index hj).1 x hx hs).1
  have hg : E.G.gap j x = 0 := by
    rcases hj with rfl|⟨k,hk,rfl⟩
    · exact (hcal.2.1 x hx.le).2 hx hs
    · exact ((hcal.1 k hk.1).2.1 x hs).trans
        (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (Or.inr ⟨k,hk,rfl⟩))
  obtain ⟨hl,hu⟩ := excess_bounds h hj ha
  have hv := sub_eq_zero.mp hg
  rw [hr,hv,target]
  refine ⟨rfl,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q_le h j)
    measureReal_nonneg) hc,?_,?_,?_⟩
  · rw [← factor h hj]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hw =>
      lt_of_le_of_lt hw (hd.trans_le ha))) hc
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl hc
  · rw [mul_left_comm (x-E.d)]
    exact mul_le_mul_of_nonneg_left hu hc

private theorem limits (h : E.valid) {J : ℕ → ℕ} {y : ℕ → ℝ}
    (hs : ∀ n, J n ∈ E.ordinary.indices ∧ 0 < y n ∧ supports (E.G.marks (J n)) (y n))
    (hy : Tendsto y atTop (𝓝 E.a))
    (hat : (∀ j ∈ E.ordinary.indices, E.G.marks j {E.a} = 0) ∨ ∀ n, y n = E.a) :
    Tendsto (fun n => E.contactError (J n)) atTop (𝓝 0) ∧
    Tendsto (fun n => E.meanPrice (J n) (y n)) atTop (𝓝 E.d) := by
  let L := c * (E.p*E.q)
  let err n := E.G.R (J n) (y n) - target E (J n)
  have hc := positive h
  have ha (n : ℕ) := lower h (hs n).1 (hs n).2.1 (hs n).2.2
  have he (n : ℕ) := estimates h (hs n).1 (hs n).2.1 (hs n).2.2
  have hd : E.d < E.a := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : 0 < L := mul_pos hc (mul_pos h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1.1)
  have hw := wins h (fun n => (hs n).1) (fun n => hd.trans_le (ha n)) (clear h hy hat)
  have herr : Tendsto err atTop (𝓝 0) := by
    have hu := hw.const_mul c
    rw [mul_zero] at hu
    refine hu.congr fun n => ?_
    simp only [err,target,(he n).1,mul_sub]
  have hya : Tendsto (fun n => y n - E.a) atTop (𝓝 0) := by
    simpa using hy.sub_const E.a
  have hx : Tendsto (fun n => (E.a-E.d)*err n) atTop (𝓝 0) := by
    simpa using herr.const_mul (E.a-E.d)
  constructor
  · obtain ⟨κ,hκ,hR⟩ := R_bound h
    have hlim : Tendsto (fun n => err n + (y n-E.a)/κ + ((y n-E.a)+(E.a-E.d)*err n))
        atTop (𝓝 0) := by
      simpa using (herr.add (hya.div_const κ)).add (hya.add hx)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    intro n
    obtain ⟨_,_,ht,hlo,hhi⟩ := he n
    obtain ⟨hr₁,hr₂⟩ := hR (J n) _ _ (ha n)
    obtain ⟨ha₁,ha₂⟩ := A_bound h (J n) (ha n)
    have h₀ : 0 ≤ (y n-E.a)/κ := div_nonneg (sub_nonneg.mpr (ha n)) hκ.le
    have h₁ := mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr ht)
    have h₂ := mul_le_of_le_one_right (sub_nonneg.mpr (ha n)) (Floor.R_le_one h.1 (J n) (y n))
    change |_ - c*E.p*E.qExcept (J n)| + |_ - (E.a-E.d)*c*E.p*E.qExcept (J n)| ≤ _
    simp only [mul_assoc]
    change |E.G.R (J n) E.a - target E (J n)| +
      |E.G.A (J n) E.a - (E.a-E.d)*target E (J n)| ≤ _
    dsimp only [err]
    refine add_le_add (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;> linarith
  · have hlim : Tendsto (fun n => E.d+((y n-E.a)+(E.a-E.d)*err n/L)) atTop (𝓝 E.d) := by
      simpa using (hya.add (hx.div_const L)).const_add E.d
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
    · intro n
      obtain ⟨_,hl,ht,hlo,hhi⟩ := he n
      have hr := hL.trans_le (hl.trans ht)
      exact le_sub_comm.mpr ((div_le_iff₀ hr).mpr hhi)
    intro n
    obtain ⟨_,hl,ht,hlo,hhi⟩ := he n
    have hr := hL.trans_le (hl.trans ht)
    have hdv := div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr ht)) hL (hl.trans ht)
    have ha' : E.a-E.d-E.G.A (J n) (y n)/E.G.R (J n) (y n) ≤
        (E.a-E.d)*err n/L := by
      refine le_trans ?_ hdv
      rw [sub_le_comm,le_div_iff₀ hr,sub_mul,div_mul_cancel₀ _ hr.ne']
      linarith
    change y n-E.G.A (J n) (y n)/E.G.R (J n) (y n) ≤ _
    dsimp only
    linarith

end Contact

theorem contact_verified (E : Normal) (h : E.valid) :
    (∀ j ∈ E.ordinary.indices, 0 < E.G.marks j {E.a} →
      E.contactError j = 0 ∧ E.meanPrice j E.a = E.d) ∧
    ((∀ j ∈ E.ordinary.indices, E.G.marks j {E.a} = 0) →
      ∀ (j : ℕ → ℕ) (y : ℕ → ℝ), (∀ n, j n ∈ E.ordinary.indices ∧
        0 < y n ∧ supports (E.G.marks (j n)) (y n)) →
      Antitone y → Tendsto y atTop (𝓝 E.a) →
      Tendsto (fun n => E.contactError (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n => E.meanPrice (j n) (y n)) atTop (𝓝 E.d)) := by
  refine ⟨?_,fun hat _ _ hs _ hy => Contact.limits h hs hy (.inl hat)⟩
  intro j hj hat
  have ha : 0 < E.a := h.2.2.2.2.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs : supports (E.G.marks j) E.a := fun ε hε =>
    hat.trans_le (measure_mono (singleton_subset_iff.mpr ⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩))
  obtain ⟨hr,hm⟩ := Contact.limits (J := fun _ => j) (y := fun _ => E.a) h
    (fun _ => ⟨hj,ha,hs⟩) tendsto_const_nhds (.inr fun _ => rfl)
  exact ⟨tendsto_nhds_unique tendsto_const_nhds hr,tendsto_nhds_unique tendsto_const_nhds hm⟩

end Sharp.PS
