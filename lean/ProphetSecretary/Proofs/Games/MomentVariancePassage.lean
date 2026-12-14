module

public import ProphetSecretary.Proofs.Games.MomentVarianceData
public import ProphetSecretary.Proofs.Games.TrialDerivative
public import ProphetSecretary.Proofs.Games.FirstReachLaw

/-! First approximate the game by finite cutoffs while keeping the
continuous ramp fixed. After taking this limit, remove the ramp. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game
variable {G : Game} {B h : ℝ} {i : ℕ}

private theorem stream_trial (hg : Flow.regular G B) (h : ℝ) :
    Tendsto (fun m => (Cut.cut G m).A 0 h) atTop (𝓝 (G.A 0 h)) := by
  let μ := Measure.dirac h
  have hi : Integrable id μ := integrable_dirac (by simp)
  have hc := Flow.gain_cont μ hi
  have ha (F : Game) (hb : F.bounded B) (hz : F.bonus = 0) :
      Trial.pay F F F 0 (Flow.gain μ) = F.A 0 h := by
    rw [Trial.pay_gain hb hz 0 μ hi,integral_dirac]
  have hv := Trial.pay_cut (gn:=fun _ => Flow.gain μ) hg.1 0 hg.1 hg.2.1 hg.2.2.1 rfl
    hg.1 hg.2.1 hc (fun _ => hc) (fun _ => Trial.gain_bound hi)
    (fun x _ _ _ ht => (hc.tendsto x).comp ht)
  rw [ha G hg.1 hg.2.1] at hv
  exact hv.congr fun m => ha _ (Cut.bounded hg.1 m) hg.2.1

private theorem label_part_nonneg (hg : Flow.regular G B) (hh : 0 ≤ h) (n : ℕ)
    (hi : i ∈ G.active) :
    0 ≤ part G (i+1) (charge G h n (i+1)) := by
  have hn (v : ℝ) : 0 ≤ charge G h n (i+1) v := by
    rw [charge,jumps,marks]
    refine add_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg_of_ae ?_)
    filter_upwards [(hg.1.2.2.1 i hi).1.2.1] with x hx
    refine mul_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))
      (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _)
        (max_le (sub_le_self h hx) hh) 2))
  refine integral_nonneg fun _ => integral_nonneg fun _ => ?_
  split
  · exact hn _
  · exact le_rfl

private theorem partial_bound (b : FiniteIneq) (hg : Flow.regular G B) (hJ : G.J = 1)
    (hh : 0 ≤ h) (A : Finset ℕ) (hA : ↑A ⊆ G.active) (n : ℕ) :
    ∀ᶠ m in atTop, let F := Cut.cut G m
      2 * F.A 0 h + (part F 0 (charge F h n 0) +
        ∑ i ∈ A, part F (i+1) (charge F h n (i+1))) ≤ h^2 := by
  have he : ∀ᶠ m in atTop, ∀ i ∈ A, i < m :=
    A.eventually_all.mpr fun i _ => eventually_gt_atTop i
  filter_upwards [he] with m hm
  let F := Cut.cut G m
  have hf : Flow.regular F B :=
    ⟨Cut.bounded hg.1 m,hg.2.1,hg.2.2.1,Cut.positive hg.1 m⟩
  let S := (Cut.finite G m).toFinset
  have hs : (S : Set ℕ) = F.active := (Cut.finite G m).coe_toFinset
  have hsub : A ⊆ S := fun i hi => (Cut.finite G m).mem_toFinset.mpr ⟨hA hi,hm i hi⟩
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_))) (b hf hJ S hs hh n)
  exact fun _ hi _ => label_part_nonneg hf hh n ((Cut.finite G m).mem_toFinset.mp hi)

theorem variance_passage (b : FiniteIneq) (hg : Flow.regular G B) (hJ : G.J = 1)
    (hh : 0 ≤ h) (A : Finset ℕ) (hA : ↑A ⊆ G.active)
    (hcut : ∀ n : ℕ, ∀ j ∈ G.indices, Tendsto (fun m =>
      part (Cut.cut G m) j (charge (Cut.cut G m) h n j)) atTop (𝓝 (part G j (charge G h n j))))
    (hramp : ∀ j ∈ G.indices, Tendsto (fun n => part G j (charge G h n j)) atTop
      (𝓝 (target G h j))) :
    2*G.A 0 h + (target G h 0 + ∑ i ∈ A, target G h (i+1)) ≤ h^2 := by
  have h0 : 0 ∈ G.indices := Or.inl rfl
  have hi (i : ℕ) (hi : i ∈ A) : i+1 ∈ G.indices := Or.inr ⟨i,hA hi,rfl⟩
  refine le_of_tendsto (tendsto_const_nhds.add ((hramp 0 h0).add
    (tendsto_finsetSum A fun i h => hramp (i+1) (hi i h)))) (.of_forall fun n => ?_)
  exact le_of_tendsto (((stream_trial hg h).const_mul 2).add ((hcut n 0 h0).add
    (tendsto_finsetSum A fun i h => hcut n (i+1) (hi i h)))) (partial_bound b hg hJ hh A hA n)

end Sharp.PS.Moment
