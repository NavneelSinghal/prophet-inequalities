module

public import ProphetSecretary.Proofs.Games.FlowEquation
public import ProphetSecretary.Proofs.Games.FlowDeriv
public import ProphetSecretary.Proofs.Games.Pending
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game Flow


/- The lower bound near expiry in the small-amount perturbation lemma.
With no labels pending, the first-arrival equation gives the initial
growth rate of the value. One fixed truncation of the stream suffices
for every sufficiently small perturbation. -/

variable {G F : Game} {B b u : ℝ}

private theorem empty_zero (hb : G.bonus = 0) : continuation G ∅ 0 = 0 := by
  let R := G.subset ∅ 0
  have hr : R.bounded 0 := by simp [R,Game.subset,bounded,intensity]
  have hl := wait_le_V hr
  have hu := Game.V_upper hr
  rw [continuation,Finset.coe_empty]
  change R.V = 0
  have hj : R.J = 0 := zero_mul _
  have hb' : R.bonus = 0 := hb
  rw [hb',hj,add_zero] at hl
  rw [hb',hj,abs_zero,add_zero,add_zero] at hu
  exact le_antisymm hu hl

private theorem finite_stream (h : regular G B) :
    Tendsto (fun s => continuation G ∅ s / s) (𝓝[>] 0) (𝓝 G.K₀) := by
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have hi : Integrable id G.ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
    filter_upwards [h.2.2.2.2] with x hx
    simpa [abs_of_pos hx.1] using hx.2
  have hc : ContinuousOn (continuation G ∅) (Icc 0 1) := Cut.continuous_v h.1 h.2.1 _
  have hg : gain G.ν 0 = ∫ y, y ∂G.ν := by
    apply integral_congr_ae
    filter_upwards [h.2.2.2.2] with y hy
    simp [pos,max_eq_left hy.1.le]
  have hl : Tendsto (income G ∅) (𝓝[>] 0) (𝓝 G.K₀) := by
    have hc' : Tendsto (continuation G ∅) (𝓝[>] 0) (𝓝 0) := by
      have hh := (hc 0 ⟨le_rfl,zero_le_one⟩).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝[Set.Icc (0:ℝ) 1] 0 from
          nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
      rwa [empty_zero h.2.1] at hh
    unfold income
    simpa [K₀,hg,Function.comp_def] using
      (((gain_cont _ hi).continuousAt.tendsto.comp hc').const_add G.J)
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl hU)
  filter_upwards [Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT zero_lt_one] with s hsd hs
  have hA : ((∅ : Finset ℕ) : Set ℕ) ⊆ G.active := by simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (continuation G ∅) (income G ∅) hs.1
    (hc.mono (Icc_subset_Icc_right hs.2.le)) (fun t ht =>
      hasDerivAt_income h hA (first_equation G B h ∅ hA) ⟨ht.1,ht.2.trans hs.2⟩)
  rw [empty_zero h.2.1,sub_zero,sub_zero] at he
  change continuation G ∅ s / s ∈ U
  exact he ▸ (show income G ∅ t ∈ U from hsub ⟨ht.1,ht.2.trans hsd.2⟩)

private theorem cut_limit (h : G.bounded B) (hint : Integrable id G.ν) :
    Tendsto (fun m => (Cut.cut G m).K₀) atTop (𝓝 G.K₀) := by
  let f (m : ℕ) := (Ioi (Cut.cutoff m)).indicator (id : ℝ → ℝ)
  have he : Tendsto (fun m => ∫ y, f m y ∂G.ν) atTop (𝓝 (∫ y, y ∂G.ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖y‖)
      (fun m => (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable)
      hint.norm ?_ ?_
    · intro m
      filter_upwards with y
      unfold f indicator
      split <;> simp
    · filter_upwards [h.2.2.2.1] with y hy
      rcases hy.1.eq_or_lt with rfl|hp
      · simp [f,indicator]
      apply tendsto_const_nhds.congr'
      filter_upwards [Cut.cutoff_tendsto.eventually (eventually_lt_nhds hp)] with n hn
      exact (indicator_of_mem (show y ∈ Ioi (Cut.cutoff n) from hn) id).symm
  apply (he.const_add G.J).congr
  intro m
  rw [show f m = _ from rfl,integral_indicator measurableSet_Ioi]
  rfl

private theorem cut_agree (h : G.Extremal) (hf : G.lowChange b u F) {m : ℕ}
    (hm : b ≤ Cut.cutoff m) (s : ℝ) :
    continuation (Cut.cut G m) ∅ s = (Cut.cut F m).v ∅ s := by
  have hν : F.ν.restrict (Ioi (Cut.cutoff m)) = G.ν.restrict (Ioi (Cut.cutoff m)) := by
    rw [← Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hm),
      hf.2.2.2.2.2.1,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hm)]
  simp [continuation,v,Game.subset,Cut.cut,V,Legal,value,play,sample,events,score,hν,
    hf.2.2.1,hf.1.2.1,h.1.2.1]
  rfl

theorem lower (h : G.Extremal) (hint : Integrable id G.ν) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ (u : ℝ) (F : Game), G.lowChange b u F →
      ∀ S : Set ℕ, ∀ s ∈ Ioc (0:ℝ) (b/G.J), s * (G.K₀ - ε) ≤ F.v S s := by
  obtain ⟨B,hB⟩ := h.1.1
  obtain ⟨m,hm⟩ := ((cut_limit hB hint).eventually
    (eventually_gt_nhds (sub_lt_self G.K₀ he))).exists
  have hr : regular (Cut.cut G m) B :=
    ⟨Cut.bounded hB m,h.1.2.1,h.2.1,Cut.positive hB m⟩
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((finite_stream hr).eventually (eventually_gt_nhds hm))
  filter_upwards [Ioo_mem_nhdsGT (Cut.cutoff_pos m),
    Ioo_mem_nhdsGT (mul_pos (show 0 < d from hd) h.2.1),
    Ioo_mem_nhdsGT h.2.1] with b hb hd' hj
  intro u F hf S s hs
  obtain ⟨A,hA⟩ := hf.1.1
  have hs' : s ∈ Icc (0:ℝ) 1 :=
    ⟨hs.1.le,hs.2.trans ((div_le_one h.2.1).mpr hj.2.le)⟩
  have hs₀ : G.K₀ - ε < continuation (Cut.cut G m) ∅ s / s :=
    hsub ⟨hs.1,hs.2.trans_lt ((div_lt_iff₀ h.2.1).mpr hd'.2)⟩
  rw [cut_agree h hf hb.2.le] at hs₀
  rw [mul_comm]
  exact ((lt_div_iff₀ hs.1).mp hs₀).le.trans
    ((Cut.v_estimate hA hf.1.2.1 ∅ hs' m).1.trans (v_mono hA hs' (empty_subset S)))

end Sharp.PS.Small
