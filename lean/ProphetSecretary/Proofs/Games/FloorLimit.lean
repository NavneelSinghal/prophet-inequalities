module

public import ProphetSecretary.Proofs.Games.FloorData
public import ProphetSecretary.Proofs.Games.FloorStage
import ProphetSecretary.Proofs.Games.CutOptimal
import ProphetSecretary.Proofs.Games.SmallValue

/-! Restore the first n labels and the stream above cutoff n. At this
resolution both games have the same finite cut. Resetting the low marks
of other labels can only decrease the expected truncation error. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game} {b : ℝ}

private theorem reset_mean {μ : Law} (ho : Offer μ) (b : ℝ) :
    (∫ x, x ∂reset μ b 0) ≤ ∫ x, x ∂μ := by
  have := ho.1
  change (∫ x, id x ∂reset μ b 0) ≤ _
  rw [reset,integral_add_measure ho.2.2.integrableOn
    ((integrable_dirac (a:=(0:ℝ)) (f:=id) (by simp)).smul_measure (measure_ne_top μ _)),
    integral_smul_measure,integral_dirac]
  simp only [id_eq,smul_zero,add_zero]
  exact setIntegral_le_integral ho.2.2 ho.2.1

theorem stage_limit (h : G.CompactGame) (hm : Small.Means G) (hb : 0 < b) :
    Tendsto (fun n => (stage G b (Iio n) (G.ν.restrict (Ioi (Cut.cutoff n)))).V)
      atTop (𝓝 G.V) := by
  let F (n : ℕ) := stage G b (Iio n) (G.ν.restrict (Ioi (Cut.cutoff n)))
  have hB := h.2.2.2.2.1
  have he (n : ℕ) : (Cut.cut (F n) n).V = (Cut.cut G n).V := by
    refine Trial.equivalent_V rfl rfl rfl ?_ ?_
    · exact Measure.restrict_restrict_of_subset Subset.rfl
    · intro i hi
      have hi' : i ∈ Iio n := hi.2
      simp only [Cut.cut,F,stage,ite_eq_left hi']
  have bounds : ∀ᶠ n in atTop, (Cut.cut G n).V ≤ (F n).V ∧
      (F n).V ≤ (Cut.cut G n).V + (Cut.cutoff n + Small.labels G n) := by
    filter_upwards [Cut.cutoff_tendsto.eventually_lt_const hb] with n hn
    have hc : G.lowChange b (allowance G b) (F n) :=
      stage_low h hm hb (Iio n) (Measure.restrict_mono (Ioi_subset_Ioi hn.le) le_rfl)
        Measure.restrict_le_self
    have hm' := (Small.sums h.1 hm hc hb).1
    have hl : Small.labels (F n) n ≤ Small.labels G n := by
      refine (Small.missing_summable hc.1 hm' n).tsum_le_tsum ?_
        (Small.missing_summable h.1.1 hm n)
      intro i
      by_cases hi : i.val < n
      · simp only [F,stage,mem_Iio,ite_eq_left hi,le_refl]
      · simp only [F,stage,mem_Iio,ite_eq_right hi,Small.missing]
        exact reset_mean (hB.2.2.1 i i.2).1 b
    obtain ⟨B,hF⟩ := hc.1.1
    rw [← he]
    refine ⟨Cut.V_le hF hc.1.2.1 n,?_⟩
    have hu := Cut.le_cut hF hc.1.2.1 n
    rw [add_assoc] at hu
    exact hu.trans (add_le_add le_rfl ((Small.error_bound hc.1 hm' n).trans
      (add_le_add le_rfl hl)))
  have ht := Cut.V_tends hB h.1.1.2.1
  have hu := ht.add (Cut.cutoff_tendsto.add (Small.sums_limit h.1 hm).1)
  rw [zero_add,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu
    (bounds.mono fun _ hx => hx.1) (bounds.mono fun _ hx => hx.2)

end Sharp.PS.Floor
