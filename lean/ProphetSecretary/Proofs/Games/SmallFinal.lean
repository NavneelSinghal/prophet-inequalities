module

public import ProphetSecretary.Proofs.Games.SmallSurvival
public import ProphetSecretary.Proofs.Games.SmallBracket
public import ProphetSecretary.Proofs.Games.SmallIntegral
public import ProphetSecretary.Proofs.Games.SmallPending
public import ProphetSecretary.Proofs.Games.SmallStream

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

theorem precision {K ε : ℝ} (hk : 0 < K) (he : 0 < ε) :
    ∃ d ∈ Ioo (0:ℝ) K, ∀ a ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc ((a-2*d)/(K+d)) ((a+d)/(K-d)),
      |r-a/K| < ε := by
  obtain ⟨d,hd,hu⟩ := exists_between (show 0 < min (K/2) (ε*K^2/2/(1+2*K)) by positivity)
  have hn := hu.trans_le (min_le_left _ _)
  have hw := (lt_div_iff₀ (by positivity : 0 < 1+2*K)).mp (hu.trans_le (min_le_right _ _))
  have hl : d < K := hn.trans (half_lt_self hk)
  refine ⟨d,⟨hd,hl⟩,?_⟩
  intro a ha r hr
  have ha' := mul_le_of_le_one_left hd.le ha.2
  have ht := mul_lt_mul_of_pos_left hn (mul_pos he hk)
  have h0 := mul_pos (mul_pos he hk) hd
  have h1 := mul_pos hd hk
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt]
    refine lt_of_lt_of_le ?_ hr.1
    rw [lt_div_iff₀ (by positivity)]
    field_simp
    linarith only [ha',hw,ht,h0,h1]
  · rw [sub_lt_iff_lt_add]
    refine lt_of_le_of_lt hr.2 ?_
    rw [div_lt_iff₀ (sub_pos.mpr hl)]
    field_simp
    linarith only [ha',hw,ht,h0,h1]

theorem J_le (h : G.Extremal) : G.J ≤ G.K₀ := by
  obtain ⟨B,hb⟩ := h.1.1
  exact le_add_of_nonneg_right (integral_nonneg_of_ae (hb.2.2.2.1.mono fun _ hx => hx.1))

theorem alpha_le (h : G.Enlarged) (j : ℕ) : G.α j ∈ Icc (0:ℝ) 1 := by
  obtain ⟨B,hb⟩ := h.1
  have := sample_prob hb
  exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans (by simp)⟩

theorem estimates (h : G.Extremal) (hm : Means G)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ F, G.lowChange b (ω b) F →
      ∀ j ∈ G.indices, ∀ y ∈ Ioc 0 b,
        |F.R j y / y - G.α j/G.K₀| < ε ∧ |F.A j y / y^2 - G.α j/(2*G.K₀)| < ε := by
  intro ε he
  have hk := h.2.1.trans_le (J_le h)
  obtain ⟨d,hd,hs⟩ := precision hk he
  filter_upwards [uniform_reach h hm hω hd.1,lower h hm.2 d hd.1,
    high h hm hω hd.1 hd.1, Ioc_mem_nhdsGT h.2.1] with b hsur hlo hhi hb F hf j _ y hy
  have hj : 0 < F.J := hf.2.2.1.symm ▸ h.2.1
  have hr (x : ℝ) (hx : x ∈ Ioc 0 b) : |F.R j x / x - G.α j/G.K₀| < ε := by
    have hu : x ≤ F.J := hx.2.trans (hb.2.trans_eq hf.2.2.1.symm)
    have hm' : Ioc (0:ℝ) (x/F.J) ⊆ Ioc 0 (b/G.J) := by
      rw [hf.2.2.1]
      exact Ioc_subset_Ioc_right (div_le_div_of_nonneg_right hx.2 h.2.1.le)
    refine hs _ (alpha_le h.1 j) _ (bracket hf.1 hj j hx.1 hu hk
      (hf.2.2.1.le.trans (J_le h)) hd.1 hd.2 (alpha_le h.1 j).1 hd.1.le ?_ ?_ ?_)
    · exact fun s ht => hsur F hf j s (hm' ht)
    · exact fun s ht w => hlo _ F hf _ s (hm' ht)
    · exact fun s ht => hhi F hf j s (hm' ht)
  refine ⟨hr _ hy,?_⟩
  rw [show G.α j/(2*G.K₀) = (G.α j/G.K₀)/2 by ring]
  exact from_R hf.1 hj j hy.1 he (fun x hx => hr x (Ioc_subset_Ioc_right hy.2 hx))

end Sharp.PS.Small
