module

public import ProphetSecretary.Proofs.Games.SmallValue
public import ProphetSecretary.Proofs.Games.SmallStable
public import ProphetSecretary.Proofs.Games.SmallReach

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

open Cut
variable {m : ℕ}

theorem tr_tendsto {b u t : ℕ → ℝ} {j : ℕ → ℕ} {F : ℕ → Game}
    (h : G.Extremal) (hm : Means G)
    (hb : Tendsto b atTop (𝓝[>] 0)) (hu : Tendsto u atTop (𝓝 0))
    (hc : ∀ n, G.lowChange (b n) (u n) (F n)) (ht : ∀ n, t n ∈ Icc (0:ℝ) 1)
    (ht1 : Tendsto t atTop (𝓝 1)) (m : ℕ) :
    Tendsto (fun n => truncated (F n) m (j n) (t n) - truncated G m (j n) 1)
      atTop (𝓝 0) := by
  obtain ⟨B,hG⟩ := h.1.1
  have := sample_prob hG
  have mp := out_map hG m
  let A (n : ℕ) := {w | (F n).H (j n) (t n) w}
  let D (n : ℕ) := {w | G.H (j n) 1 w}
  have ha (n : ℕ) : MeasurableSet (A n) := by
    obtain ⟨C,hF⟩ := (hc n).1.1
    exact measurableSet_setOfPred.mpr
      ((measurable_H hF (hc n).1.2.1 (j n)).comp (measurable_id.prodMk measurable_const))
  have hd (n : ℕ) : MeasurableSet (D n) := measurableSet_setOfPred.mpr
    ((measurable_H hG h.1.2.1 (j n)).comp (measurable_id.prodMk measurable_const))
  let Z (n : ℕ) := (out m ⁻¹' A n).indicator (1 : Sample → ℝ) -
    (out m ⁻¹' D n).indicator 1
  have hz : Tendsto (fun n => ∫ w, Z n w ∂G.sample) atTop (𝓝 (∫ _ : Sample, (0:ℝ) ∂G.sample)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n =>
      ((measurable_const.indicator (mp.measurable (ha n))).sub
        (measurable_const.indicator (mp.measurable (hd n)))).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      refine .of_forall fun w => ?_
      simp only [Z,Pi.sub_apply,Set.indicator,Pi.one_apply]
      split_ifs <;> norm_num
    · have he := stable (j:=j) h (fun n => (hc n).1) (fun n => (hc n).2.1)
        (fun n => (hc n).2.2.1) ht ht1 (uniform_value h hm hb hu hc) m
      filter_upwards [he] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw] with n hn
      simp only [Z,Pi.sub_apply,Set.indicator,mem_preimage,A,D,mem_ofPred_eq,hn,sub_self]
  rw [integral_zero] at hz
  refine hz.congr' ?_
  filter_upwards [(hb.mono_right nhdsWithin_le_nhds).eventually_lt_const (cutoff_pos m)]
    with n hn
  change (∫ w, Z n w ∂G.sample) = (cut (F n) m).sample.real (A n) - (cut G m).sample.real (D n)
  rw [same_sample h.1 (hc n) hn.le,← mp.measureReal_preimage (ha n).nullMeasurableSet,
    ← mp.measureReal_preimage (hd n).nullMeasurableSet]
  simp only [Z,Pi.sub_apply]
  have hi : Integrable (1 : Sample → ℝ) G.sample := integrable_const _
  rw [integral_sub (hi.indicator (mp.measurable (ha n)))
      (hi.indicator (mp.measurable (hd n))),
    integral_indicator_one (mp.measurable (ha n)),integral_indicator_one (mp.measurable (hd n))]


theorem reach_seq {b u t : ℕ → ℝ} {j : ℕ → ℕ} {F : ℕ → Game}
    (h : G.Extremal) (hm : Means G)
    (hb : Tendsto b atTop (𝓝[>] 0)) (hu : Tendsto u atTop (𝓝 0))
    (hc : ∀ n, G.lowChange (b n) (u n) (F n)) (ht : ∀ n, t n ∈ Icc (0:ℝ) 1)
    (ht1 : Tendsto t atTop (𝓝 1)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, |reach (F n) (j n) (t n) - G.α (j n)| < ε := by
  obtain ⟨hl,hs⟩ := sums_limit h hm
  have ha : Tendsto (loss G) atTop (𝓝 0) := by
    unfold loss
    simpa using (hl.add hs).div_const G.J
  have he' : 0 < ε/4 := by positivity
  obtain ⟨m,hsmall⟩ := (ha.eventually_lt_const he').exists
  have hz : Tendsto (fun n => u n/G.J) atTop (𝓝 0) := by simpa using hu.div_const G.J
  have htr := tr_tendsto (j:=j) h hm hb hu hc ht ht1 m
  filter_upwards [hb.eventually self_mem_nhdsWithin,hz.eventually_lt_const he',
    (tendsto_iff_dist_tendsto_zero.mp htr).eventually_lt_const he'] with n hbn hun hn
  rw [Real.dist_eq,sub_zero] at hn
  obtain ⟨hmf,h1,h2⟩ := sums h hm (hc n) hbn
  have hj : 0 < (F n).J := (hc n).2.2.1.symm ▸ h.2.1
  have hx := reach_error (hc n).1 hj hmf m (j n) (ht n)
  have hy := reach_error h.1 h.2.1 hm m (j n) (t:=1) ⟨zero_le_one,le_rfl⟩
  have h3 : loss (F n) m ≤ loss G m + u n/G.J := by
    rw [loss,loss,(hc n).2.2.1,← add_div]
    refine div_le_div_of_nonneg_right ?_ h.2.1.le
    linarith only [h1 m,h2 m]
  change |reach (F n) (j n) (t n) - reach G (j n) 1| < ε
  rw [abs_lt] at hn ⊢
  rw [abs_le] at hx hy
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,h3,hn.1,hn.2,hsmall,hun]


theorem uniform_reach (h : G.Extremal) (hm : Means G)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ F, G.lowChange b (ω b) F → ∀ j : ℕ,
      ∀ s ∈ Ioc (0:ℝ) (b/G.J), |reach F j (1-s) - G.α j| ≤ ε := by
  by_contra hn
  have hh : ∃ᶠ b in 𝓝[>] (0:ℝ), ∃ F, G.lowChange b (ω b) F ∧ ∃ j : ℕ,
      ∃ s ∈ Ioc (0:ℝ) (b/G.J), ε < |reach F j (1-s) - G.α j| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_lt] using hn
  have hj := h.2.1
  obtain ⟨b,hb,hb'⟩ := exists_seq_forall_of_frequently
    (hh.and_eventually (show ∀ᶠ b in 𝓝[>] (0:ℝ), b ≤ G.J from
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hj)).mono fun _ hb => hb.2))
  choose F hf j s hs hbad using fun n => (hb' n).1
  have ht (n : ℕ) : 1 - s n ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((hs n).2.trans ((div_le_one hj).mpr (hb' n).2)),
      sub_le_self _ (hs n).1.le⟩
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hu : Tendsto (fun n => b n/G.J) atTop (𝓝 0) := by
      simpa using (hb.mono_right nhdsWithin_le_nhds).div_const G.J
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (hs n).1.le) (fun n => (hs n).2)
  have ht1 : Tendsto (fun n => 1-s n) atTop (𝓝 1) := by simpa using hs0.const_sub 1
  obtain ⟨n,hf'⟩ := (reach_seq (j:=j) h hm hb (hω.comp hb) hf ht ht1 ε he).exists
  exact (hbad n).not_gt hf'

end Sharp.PS.Small
