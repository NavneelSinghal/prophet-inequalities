module

public import ProphetSecretary.Proofs.Games.RaiseData
public import ProphetSecretary.Proofs.Games.TrialChange
import all ProphetSecretary.Proofs.Games.TrialRestorePay

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game Restore

variable {G F : Game} {i : ℕ} {y : ℝ}

theorem joint_price_eq (G : Game) (i j : ℕ) (t : ℝ) (w : Sample) :
    (G.without (i+1)).W j t w =
      G.v (((G.without (i+1)).without j).pending w t) (1-t) := by
  refine Trial.equivalent_V ?_ rfl rfl rfl (fun _ _ => rfl)
  ext k
  exact ⟨fun hk => ⟨hk.1.1,hk.2⟩,fun hk => ⟨hk.2.1.1,hk.2⟩⟩

/-- Once i is withheld its law cannot affect any of the continuations.
Omitting the additional source j can only lower this price. -/
theorem joint_price_le (h : Setup G i y) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (w : Sample) :
    (G.without (i+1)).W j t w ≤ (G.raised i y).W (i+1) t w := by
  let S := (G.without (i+1)).pending w t
  have hf : (G.raised i y).W (i+1) t w = G.v S (1-t) := by
    refine Trial.equivalent_V rfl rfl rfl rfl ?_
    intro k hk
    have hne : k ≠ i := fun e => hk.2.1.2 (congrArg Nat.succ e)
    exact Function.update_of_ne hne _ _
  rw [hf,joint_price_eq]
  apply v_mono h.bound ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩
  exact fun _ hk => ⟨hk.1.1,hk.2⟩

theorem joint_eq (G : Game) (i j : ℕ) (x t : ℝ) :
    G.jointGain i j x (1-t) = ∫ w, pos (x-(G.without (i+1)).W j t w) ∂G.sample := by
  rw [jointGain,sub_sub_cancel]
  simp only [joint_price_eq]

private theorem cross_int {D B : ℝ} (hg : G.bounded B) (hf : F.bounded D)
    (hb : F.bonus = 0) (j : ℕ) (x : ℝ) :
    Integrable (amountGain F j (Measure.dirac x)) (G.sample.prod uniform) := by
  have := sample_prob hg
  have hi : Integrable id (Measure.dirac x) := integrable_dirac (by simp)
  exact Integrable.of_bound (amount_meas hf hb j hi).aestronglyMeasurable _
    (.of_forall (amount_bound hf hb j hi))

/-- The trial payoff is bounded by the joint gain with sources i+1
and j absent. The map to the entire array of independent uniform clocks
has the same law before and after the raise (Restore.same_price_law). -/
theorem trial_upper (h : Setup G i y) (hf : (G.raised i y).bounded G.V) (j : ℕ) (x : ℝ) :
    (G.raised i y).A (i+1) x ≤ G.integratedGain i j x := by
  let F := G.raised i y
  let D := G.without (i+1)
  have hd : D.bounded G.V := bounded_without h.bound _
  have hb : F.bonus = 0 := h.unit.1.2.1
  have hb' : D.bonus = 0 := h.unit.1.2.1
  have := sample_prob h.bound
  have := sample_prob hf
  have hx : Integrable id (Measure.dirac x) := integrable_dirac (by simp)
  have hp := paid_int hf hb hf hb (i+1) hx
  have ha := amount_int hf hb (i+1) hx
  have hu := cross_int h.bound hf hb (i+1) x
  have hv := cross_int h.bound hd hb' j x
  have he := Trial.pay_gain hf hb (i+1) _ hx
  rw [integral_dirac] at he
  rw [← he,total_paid hf hb hf hb _ hx,← integral_prod_symm _ hp]
  calc
    _ ≤ ∫ z, amountGain F (i+1) (Measure.dirac x) z ∂F.sample.prod uniform := by
      apply integral_mono hp ha
      intro z
      unfold paidGain
      split
      · exact le_rfl
      · simp only [amountGain,Flow.gain,integral_dirac]
        exact le_max_right _ _
    _ = ∫ z, amountGain F (i+1) (Measure.dirac x) z ∂G.sample.prod uniform := by
      rw [integral_prod_symm _ ha,integral_prod_symm _ hu]
      apply integral_congr_ae
      filter_upwards with t
      exact same_price_law h.bound hf hb (i+1) (unit t) (Flow.gain_cont _ hx)
    _ ≤ ∫ z, amountGain D j (Measure.dirac x) z ∂G.sample.prod uniform := by
      apply integral_mono hu hv
      intro z
      simp only [amountGain,Flow.gain,integral_dirac]
      exact max_le_max (sub_le_sub_left (joint_price_le h j (unit _) _) x) le_rfl
    _ = G.integratedGain i j x := by
      have ht := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
        (G.jointGain i j x) 1
      rw [sub_self,sub_zero] at ht
      rw [integratedGain,← ht,intervalIntegral.integral_of_le zero_le_one,
        integral_prod_symm _ hv]
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
        ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [joint_eq,amountGain,Flow.gain,integral_dirac,D.W_clamp j _ (Ioc_subset_Icc_self ht)]
      rfl

end Sharp.PS.Raise
