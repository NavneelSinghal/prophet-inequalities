module

public import ProphetSecretary.Proofs.Games.NormalData
public import ProphetSecretary.Proofs.Games.NormalFloor
public import ProphetSecretary.Proofs.Games.NormalGap

/-! The distinguished label and the probability that ordinary labels pay zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

/-- All positive marks are at least d, so finiteness of the intensity
above d/2 suffices. Every other label must sometimes pay zero, since
its positive support is separated from d by a common gap. -/
theorem first_label {G : Game} (h : G.Extremal)
    (hp : ∃ b > (0:ℝ), ∀ᵐ w ∂G.sample, b ≤ G.M w) (hc : G.calibrated)
    (hr : ∀ j ∈ G.indices, ∀ x > 0, 0 < G.R 0 x ∧ G.R 0 x ≤ G.R j x)
    (hpos : 0 < c) :
    G.finiteCount ∧ ∃ i ∈ G.active, ∃ d > (0:ℝ), (∀ᵐ x ∂G.law i, d ≤ x) ∧
      (∀ x > d, 0 < G.law i (Iic x)) ∧ ∀ k ∈ G.active, k ≠ i → 0 < G.law k (Iic 0) := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  obtain ⟨i,hi,d,hd,hl,hm⟩ := distinguished h hp
  obtain ⟨a,ha,hs⟩ := separation h hc hr hpos hi hd hl
  have hgap (k : ℕ) (hk : k ∈ G.active) (hne : k ≠ i) :
      ∀ᵐ x ∂G.law k, 0 < x → a ≤ x := by
    filter_upwards [Cal.support_ae (G.law k)] with x hx hx'
    exact hs (k+1) (.inr ⟨k,hk,rfl⟩) (fun he => hne (Nat.succ.inj he)) x hx' hx
  have hnear (k : ℕ) (hk : k ∈ G.active) (x : ℝ) (hx : d < x) :
      0 < G.law k (Iic x) := by
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have he := Floor.cdf_eq (b := x) hb hk
    rw [measureReal_def,hz,ENNReal.toReal_zero,zero_mul] at he
    exact (hm x hx).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp he)
  refine ⟨?_,i,hi,d,hd,hl,hnear i hi,?_⟩
  · refine lt_of_le_of_lt (measure_mono_ae ?_) (hb.2.2.2.2.2 _ (half_pos hd))
    change ∀ᵐ x ∂G.intensity, 0 < x → d/2 < x
    rw [intensity,ae_add_measure_iff,Measure.ae_sum_iff]
    constructor
    · filter_upwards [Cal.support_ae G.ν] with x hx hx'
      exact (half_lt_self hd).trans_le (ha.le.trans
        (hs 0 (.inl rfl) (Nat.succ_ne_zero i).symm x hx' hx))
    · intro k
      split
      · rename_i hk
        apply ae_restrict_of_ae
        by_cases hki : k = i
        · subst k
          exact hl.mono fun _ hx _ => (half_lt_self hd).trans_le hx
        · exact (hgap k hk hki).mono fun _ hx hx' =>
            (half_lt_self hd).trans_le (ha.le.trans (hx hx'))
      · simp
  · intro k hk hne
    obtain ⟨x,hx,hxa⟩ := exists_between ha
    refine (hnear k hk x hx).trans_le (measure_mono_ae ?_)
    filter_upwards [hgap k hk hne] with y hy hy'
    exact le_of_not_gt fun hpos' => hxa.not_ge ((hy hpos').trans hy')

end Sharp.PS.Normalize
