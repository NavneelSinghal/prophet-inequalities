module

public import ProphetSecretary.Proofs.Games.SmallEquality
public import ProphetSecretary.Proofs.Games.SmallSums

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

open Cut

theorem error_bound (h : G.Enlarged) (hm : Means G) (m : ℕ) :
    error G m ≤ cutoff m + labels G m := by
  obtain ⟨B,hb⟩ := h.1
  let f (i : G.active) (w : Sample) := ENNReal.ofReal (missing m i (w.1 i).2)
  have he (i : G.active) : Measurable (missing m i) := by
    unfold missing; split <;> fun_prop
  have hf (i : G.active) : Measurable (f i) :=
    (he i).ennreal_ofReal.comp (mark_marginal hb i i.2).measurable
  have hi (i : G.active) : Integrable (missing m i) (G.law i) := by
    have ho := (hb.2.2.1 i i.2).1
    have := ho.1
    unfold missing
    split
    · exact ho.2.2.inf (integrable_const _)
    · exact ho.2.2
  have hx (i : G.active) : (∫⁻ w, f i w ∂G.sample) =
      ENNReal.ofReal (∫ x, missing m i x ∂G.law i) := by
    have hn := (hb.2.2.1 i i.2).1.2.1.mono fun _ hx => missing_nonneg m i hx
    rw [ofReal_integral_eq_lintegral_ofReal (hi i) hn]
    exact (mark_marginal hb i i.2).lintegral_comp (he i).ennreal_ofReal
  have hn : 0 ≤ labels G m := tsum_nonneg (missing_int_nonneg h m)
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal_iff hn).mp ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (tail_int hb m) (.of_forall (tail_nonneg G m)),
    labels,ENNReal.ofReal_tsum_of_nonneg (missing_int_nonneg h m) (missing_summable h hm m)]
  simp_rw [← hx]
  rw [← lintegral_tsum (fun i => (hf i).aemeasurable)]
  refine lintegral_mono fun w => ?_
  by_cases ht : (∑' i, f i w) = ⊤
  · rw [ht]; exact le_top
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  refine tail_le G m ENNReal.toReal_nonneg (fun i hi him => ?_)
  have hz := ENNReal.toReal_mono ht (le_tsum (fun k => f k w) (⟨i,hi⟩ : G.active))
  have hiw : f ⟨i,hi⟩ w = ENNReal.ofReal (w.1 i).2 := by
    simp [f,missing,not_lt.mpr him]
  rw [hiw] at hz
  rcases le_total (w.1 i).2 0 with hl|hl
  · exact hl.trans ENNReal.toReal_nonneg
  · simpa only [ENNReal.toReal_ofReal hl] using hz


theorem uniform_value (h : G.Extremal) (hm : Means G)
    {b u : ℕ → ℝ} {F : ℕ → Game} (hb : Tendsto b atTop (𝓝[>] 0))
    (hu : Tendsto u atTop (𝓝 0)) (hc : ∀ n, G.lowChange (b n) (u n) (F n)) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ S : Set ℕ, ∀ s ∈ Icc (0:ℝ) 1,
      |(F n).v S s - G.v S s| < ε := by
  intro ε he
  obtain ⟨B,hb'⟩ := h.1.1
  have hn := cutoff_tendsto.add (sums_limit h hm).1
  rw [zero_add] at hn
  obtain ⟨m,hm'⟩ := (hn.eventually_lt_const (half_pos he)).exists
  change cutoff m + labels G m < ε/2 at hm'
  filter_upwards [hb.eventually self_mem_nhdsWithin,
    (hb.mono_right nhdsWithin_le_nhds).eventually_lt_const (cutoff_pos m),
    hu.eventually_lt_const (half_pos he)] with n hbn hmn hun S s hs
  obtain ⟨C,hf⟩ := (hc n).1.1
  obtain ⟨hmf,hl,_⟩ := sums h hm (hc n) hbn
  have ha := v_estimate hb' h.1.2.1 S hs m
  have hd := v_estimate hf (hc n).1.2.1 S hs m
  rw [same_value h.1 (hc n) hmn.le] at hd
  rw [abs_lt]
  constructor
  · linarith only [hd.1,ha.2,error_bound h.1 hm m,hm',he]
  · linarith only [hd.2,ha.1,error_bound (hc n).1 hmf m,hl m,hm',hun]

end Sharp.PS.Small
