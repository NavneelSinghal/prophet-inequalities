module

public import ProphetSecretary.Proofs.Games.MassLimits
public import ProphetSecretary.Proofs.Games.MassBefore
public import ProphetSecretary.Proofs.Games.MassExpiry
public import ProphetSecretary.Proofs.Games.MassEligibility
public import ProphetSecretary.Proofs.Games.MassGain
import Mathlib.Tactic.Linarith

/-! Pass the two survival estimates and the two eligibility and gain
estimates to the common limit. Enlarging the upper bound on marks
weakens both lower estimates. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game

variable {E : Normal} {J : ℕ → ℕ} {a V W q α R : ℝ}

private theorem I_lim (ha : 0 ≤ a) (hV : 0 ≤ V) {Q : ℕ → ℝ}
    (hQ : ∀ n, Q n ∈ Ioc (0:ℝ) 1) (hq : 0 < q) (ht : Tendsto Q atTop (𝓝 q)) :
    Tendsto (fun n => I a V (Q n)) atTop (𝓝 (I a V q)) := by
  have hg : Tendsto (fun n => Γ V (Q n)) atTop (𝓝 (Γ V q)) :=
    (((tendsto_const_nhds.div ht hq.ne').log
      (div_pos zero_lt_one hq).ne').const_mul V).const_add 1
  simp only [I,intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_of_dominated_convergence (fun _ => a)
    (fun n => (show Continuous (fun s => (1-s) * pos (a-Γ V (Q n)*s)) by
      unfold pos; fun_prop).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hn : 0 ≤ Γ V (Q n) := add_nonneg zero_le_one
      (mul_nonneg hV (log_nonneg ((one_le_div (hQ n).1).mpr (hQ n).2)))
    have hp : 0 ≤ pos (a-Γ V (Q n)*s) := le_max_right _ _
    rw [norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hp)]
    exact (mul_le_of_le_one_left hp (sub_le_self _ hs.1.le)).trans
      (max_le (sub_le_self _ (mul_nonneg hn hs.1.le)) ha)
  · exact .of_forall fun s =>
      (((hg.mul_const s).const_sub a).max tendsto_const_nhds).const_mul (1-s)

private theorem I_anti (hV : V ≤ W) (hq : q ∈ Ioc (0:ℝ) 1) :
    I a W q ≤ I a V q := by
  have hΓ : Γ V q ≤ Γ W q := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hV (log_nonneg ((one_le_div hq.1).mpr hq.2)))
  have hi (w : ℝ) : IntervalIntegrable (fun s => (1-s) * pos (a-Γ w q*s)) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold pos; fun_prop) _ _
  refine intervalIntegral.integral_mono_on zero_le_one (hi W) (hi V) ?_
  exact fun s hs => mul_le_mul_of_nonneg_left (max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hΓ hs.1) _) le_rfl) (sub_nonneg.mpr hs.2)

private theorem B_anti (hV : V ≤ W) (hq : q ≤ 1) : B a W q ≤ B a V q := by
  have hm : cutoff a W q ≤ cutoff a V q := min_le_min le_rfl (max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hV (sub_nonneg.mpr hq)) _) le_rfl)
  have hv : cutoff a V q ≤ 1 := min_le_left _ _
  have hw : cutoff a W q ≤ 1 := hm.trans hv
  unfold B
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 2 - cutoff a V q - cutoff a W q by
    linarith only [hv,hw])]

theorem Limits.estimates (hl : Limits E J q α R) (h : E.valid) (hV : E.G.V ≤ V) :
    Estimates E V q α R := by
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  have hq' := hq.trans_le hl.q_mem.1
  have ha : 0 < E.a := h.2.2.2.2.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := sample_prob (show E.ordinary.bounded E.G.V from bounded_without h.2.2.2.1 1)
  have hQ (n : ℕ) : E.qExcept (J n) ∈ Ioc (0:ℝ) 1 :=
    ⟨hq.trans_le (Contact.q_le h _),(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have ht := I_lim ha.le h.2.2.2.1.1 hQ hq' hl.q_lim
  have hc : Continuous (B E.a E.G.V) := by
    unfold B cutoff pos
    fun_prop
  refine ⟨hl.q_mem,hl.α_mem,hl.r_mem,?_,?_,?_,?_⟩
  · exact le_of_tendsto_of_tendsto'
      (((hl.q_lim.sub_const E.q).mul hl.after_lim).const_add (1-c)) hl.α_lim
      (fun n => expiry h (hl.index n))
  · exact le_of_tendsto_of_tendsto' (hl.r_lim.sub_const _) hl.after_lim
      (fun n => before h (hl.index n))
  · refine (mul_le_mul_of_nonneg_left (B_anti hV hl.q_mem.2) hl.α_mem.1).trans ?_
    exact le_of_tendsto_of_tendsto' (hl.α_lim.mul (hc.continuousAt.tendsto.comp hl.q_lim))
      hl.after_lim (fun n => eligibility h (hl.index n))
  · refine (mul_le_mul_of_nonneg_left (I_anti hV ⟨hq',hl.q_mem.2⟩) hl.α_mem.1).trans ?_
    exact le_of_tendsto_of_tendsto' (hl.α_lim.mul ht) hl.a_lim
      (fun n => gain h (hl.index n))

theorem estimates (h : E.valid) (hV : E.G.V ≤ V) : ∃ q α R : ℝ, Estimates E V q α R := by
  obtain ⟨_,q,α,R,hl⟩ := limits h
  exact ⟨q,α,R,hl.estimates h hV⟩

end Sharp.PS.Mass
