module

public import ProphetSecretary.Proofs.Games.MomentCharge
public import ProphetSecretary.Proofs.Games.TrialPayLimit

/-! Continuity of each smoothed jump payment under the finite restrictions
in cap.tex. In a label's squared difference both independent draws are
rounded, using the product of the two rounded laws. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game Cut
variable {G : Game} {B h v : ℝ} {μ : Law} {j : ℕ}

namespace Charge

private theorem fixed {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ m in atTop, rnd m x = x := by
  rcases hx.eq_or_lt with he|hl
  · subst x
    exact .of_forall fun m => by simp [rnd]
  · filter_upwards [cutoff_tendsto.eventually (gt_mem_nhds hl)] with m hm
    exact ite_eq_left hm

private theorem rounded_single (G : Game) (j m : ℕ) {f : ℝ → ℝ}
    (hm : Measurable f) (hz : f 0 = 0) :
    (∫ x, f x ∂(cut G m).marks j) = ∫ x, f (rnd m x) ∂G.marks j := by
  cases j with
  | zero =>
    change (∫ x in Ioi (cutoff m), f x ∂G.ν) = _
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases h : cutoff m < x <;> simp [h,indicator,rnd,hz]
  | succ i =>
    exact integral_map (rnd_meas m).aemeasurable hm.aestronglyMeasurable

private theorem rounded_label [IsProbabilityMeasure μ] (m : ℕ) (h v : ℝ) :
    labelJump (μ.map (rnd m)) h v =
      ∫ p, difference h v (Prod.map (rnd m) (rnd m) p) ∂μ.prod μ := by
  have : IsProbabilityMeasure (μ.map (rnd m)) :=
    (Measure.isProbabilityMeasure_map_iff (rnd_meas m).aemeasurable).mpr inferInstance
  rw [label_as_prod,Measure.map_prod_map _ _ (rnd_meas m) (rnd_meas m)]
  have hm : Continuous (difference h v) := by unfold difference drop pos; fun_prop
  exact integral_map ((rnd_meas m).prodMap (rnd_meas m)).aemeasurable hm.aestronglyMeasurable

theorem jump_cut (hg : Flow.regular G B) (hh : 0 ≤ h) (hj : j ∈ G.indices)
    {a : ℕ → ℝ} (hn : ∀ m, 0 ≤ a m) (ha : Tendsto a atTop (𝓝 v)) :
    Tendsto (fun m => jumps (cut G m) h j (a m)) atTop (𝓝 (jumps G h j v)) := by
  cases j with
  | zero =>
    have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
    refine (stream_limit (μ := G.ν) ha rnd_meas
      (hg.2.2.2.2.mono fun _ hx => fixed hx.1.le) h).congr fun m => ?_
    symm
    apply rounded_single G 0 m (f := fun x => drop h (a m) x ^ 2)
    · unfold drop pos; fun_prop
    · simp [drop,pos,min_eq_left hh,max_eq_right (neg_nonpos.mpr (hn m))]
  | succ i =>
    have hi : i ∈ G.active := by simpa [indices] using hj
    have := (hg.1.2.2.1 i hi).1.1
    have ho := (hg.1.2.2.1 i hi).1.2.1
    have hf : ∀ᵐ p ∂(G.law i).prod (G.law i),
        ∀ᶠ m in atTop, Prod.map (rnd m) (rnd m) p = p := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ho,
        measurePreserving_snd.quasiMeasurePreserving.ae ho] with p hp hq
      filter_upwards [fixed hp,fixed hq] with m he hf
      simp only [Prod.map,he,hf]
    refine (label_limit (μ := G.law i) ha (fun m => (rnd_meas m).prodMap (rnd_meas m))
      hf h).congr fun m => ?_
    exact (rounded_label (μ := G.law i) m h (a m)).symm

theorem ramp_cut (hg : Flow.regular G B) (hh : 0 ≤ h) (n : ℕ) (hj : j ∈ G.indices)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 v)) :
    Tendsto (fun m => ramp ((cut G m).marks j) h n (a m)) atTop
      (𝓝 (ramp (G.marks j) h n v)) := by
  obtain ⟨hf,hn⟩ := marks_facts hg hj
  refine (reward_limit hh n ha rnd_meas (hn.mono fun _ hx => fixed hx)
    (fun m => .of_forall (rnd_nonneg m))).congr fun m => ?_
  symm
  apply rounded_single G j m (f := reward h n (a m))
  · unfold reward saved pos; fun_prop
  · simp [reward,saved,pos,max_eq_left hh]

theorem mass_cut (hg : Flow.regular G B) (hj : j ∈ G.indices) (m : ℕ) :
    ((cut G m).marks j).real univ ≤ (G.marks j).real univ := by
  cases j with
  | zero =>
    have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
    change (G.ν.restrict (Ioi (cutoff m))).real univ ≤ G.ν.real univ
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)
  | succ i =>
    change ((G.law i).map (rnd m)).real univ ≤ (G.law i).real univ
    rw [measureReal_def,Measure.map_apply (rnd_meas m) MeasurableSet.univ,preimage_univ]
    exact le_rfl

end Charge
open Charge

theorem part_charge_cut (hg : Flow.regular G B) (hh : 0 ≤ h) (n : ℕ) (hj : j ∈ G.indices) :
    Tendsto (fun m => part (cut G m) j (charge (cut G m) h n j)) atTop
      (𝓝 (part G j (charge G h n j))) := by
  have hcut (m : ℕ) : Flow.regular (cut G m) B :=
    ⟨Cut.bounded hg.1 m,hg.2.1,hg.2.2.1,Cut.positive hg.1 m⟩
  have he : ∀ᶠ m in atTop, j ∈ (cut G m).indices := by
    cases j with
    | zero => exact .of_forall fun m => Or.inl rfl
    | succ i =>
      have hi : i ∈ G.active := by simpa [indices] using hj
      filter_upwards [eventually_gt_atTop i] with m hm
      exact Or.inr ⟨i,⟨hi,hm⟩,rfl⟩
  -- For early cutoffs a label may not yet be present. Any bounded continuous
  -- fee suffices on this finite initial segment.
  let f (m : ℕ) := if j ∈ (cut G m).indices then charge (cut G m) h n j else charge G h n j
  have hc (m : ℕ) : Continuous (f m) := by
    unfold f
    split_ifs with hmem
    · exact charge_cont (hcut m) hh n hmem
    · exact charge_cont hg hh n hj
  have hb (m : ℕ) (x : ℝ) (hx : 0 ≤ x) : |f m x| ≤ 2*h^2*(G.marks j).real univ := by
    unfold f
    split_ifs with hmem
    · exact (charge_bound (hcut m) hh n hmem x hx).trans
        (mul_le_mul_of_nonneg_left (mass_cut hg hj m) (by positivity))
    · exact charge_bound hg hh n hj x hx
  refine (Trial.pay_cut (G := G) (R := G) (F := G) (gn := f) hg.1 j hg.1 hg.2.1
    hg.2.2.1 rfl hg.1 hg.2.1 (charge_cont hg hh n hj) hc hb ?_).congr' ?_
  · intro x _ a hn ha
    refine ((jump_cut hg hh hj hn ha).add (ramp_cut hg hh n hj ha)).congr' ?_
    filter_upwards [he] with m hm
    simp only [f,ite_eq_left hm,charge]
  · filter_upwards [he] with m hm
    simp only [f,ite_eq_left hm,part]

end Sharp.PS.Moment
