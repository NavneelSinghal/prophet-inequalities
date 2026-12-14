module

public import ProphetSecretary.Proofs.Games.Early
public import ProphetSecretary.Proofs.Games.ClipReach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lower bounds on the expected elapsed time in ps/at.tex, Lemma lem:slope.
The constants work uniformly over all subsets of pending labels. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game
open PS.Clip

variable {G : Game} {B δ x : ℝ} {r : Policy}

namespace Duration

def hit (G : Game) (x δ : ℝ) (z : ℝ × Sample) :=
  ind (∃ e ∈ G.events z.2, e.1 ≤ δ ∧ x < amount e)

theorem integrable_hit (h : G.bounded B) (x δ : ℝ) :
    Integrable (hit G x δ) (uniform.prod G.sample) := by
  have := sample_prob h
  exact measurePreserving_snd.integrable_comp_of_integrable
    ((integrable_const (1:ℝ)).indicator (G.measurable_early x δ))

theorem hit_mean (h : G.bounded B) (hx : 0 ≤ x) (hc : G.intensity (Ioi x) < ⊤)
    (hδ : δ ∈ Ioo (0:ℝ) 1) :
    (∫ z, hit G x δ z ∂uniform.prod G.sample) ≤ δ * G.count x := by
  have := sample_prob h
  let A := {w | ∃ e ∈ G.events w, e.1 ≤ δ ∧ x < amount e}
  have hm : MeasurableSet A := G.measurable_early x δ
  change (∫ z, A.indicator (fun _ => (1:ℝ)) z.2 ∂uniform.prod G.sample) ≤ _
  rw [integral_pull measurePreserving_snd (measurable_const.indicator hm),
    integral_indicator hm, setIntegral_const,smul_eq_mul,mul_one]
  exact prob_early_le h hx hc hδ

theorem hit_nonneg (G : Game) (x δ : ℝ) (z : ℝ × Sample) : 0 ≤ hit G x δ z := by
  unfold hit ind
  split <;> simp

theorem hit_eq_one {z : ℝ × Sample} (hδ : δ ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x)
    (ht : elapsed (G.play r z) < δ) (ha : x < amount (G.play r z)) :
    hit G x δ z = 1 := by
  refine ite_eq_left ?_
  rcases G.play_mem_or_expiry r z with he|he
  · exact ⟨_,he,((min_lt_iff.mp ht).resolve_left hδ.2.not_gt).le,ha⟩
  · rw [he] at ha
    exact (hx.not_gt ha).elim

/-- On a late stop we use B ≤ (B/δ)T directly, where T is the elapsed time. -/
theorem value_upper (h : G.bounded B) (hb : G.bonus = 0) (hr : G.Legal r)
    (hx : 0 < x) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    G.value r ≤ x + B*(δ*G.count x) +
      (B/δ + G.J) * ∫ z, elapsed (G.play r z) ∂uniform.prod G.sample := by
  have := sample_prob h
  have hi := (integrable_hit h x δ).const_mul B
  have ht := (elapsed_int h hr).const_mul (B/δ + G.J)
  have he : G.value r ≤ ∫ z, x + B*hit G x δ z +
      (B/δ + G.J)*elapsed (G.play r z) ∂uniform.prod G.sample := by
    refine integral_mono_ae (integrable_score h hr) (((integrable_const x).add hi).add ht) ?_
    filter_upwards [elapsed_range h r,
      (measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae (amounts_bounded h)]
      with z hz hu
    change G.score (G.play r z) ≤ x + B*hit G x δ z + (B/δ+G.J)*elapsed (G.play r z)
    rw [score,hb,zero_mul,add_zero,add_mul,← add_assoc]
    apply add_le_add_left
    have hu' : amount (G.play r z) ≤ B := by
      rcases G.play_mem_or_expiry r z with ht'|ht'
      · exact hu _ ht'
      · rw [ht']; exact h.1
    have hp := mul_nonneg h.1 (hit_nonneg G x δ z)
    have hq := mul_nonneg (div_nonneg h.1 hδ.1.le) hz.1
    rcases le_or_gt δ (elapsed (G.play r z)) with hl|hl
    · have hlate := mul_le_mul_of_nonneg_left hl (div_nonneg h.1 hδ.1.le)
      rw [div_mul_cancel₀ _ hδ.1.ne'] at hlate
      linarith only [hu',hx,hp,hlate]
    rcases lt_or_ge x (amount (G.play r z)) with ha|ha
    · rw [hit_eq_one hδ hx.le hl ha,mul_one]
      linarith only [hu',hx,hq]
    · linarith only [ha,hp,hq]
  have hi' : Integrable (fun z => x + B*hit G x δ z) (uniform.prod G.sample) :=
    (integrable_const x).add hi
  rw [integral_add hi' ht,integral_add (integrable_const x) hi,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at he
  exact he.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hit_mean h hx.le (h.2.2.2.2.2 x hx) hδ) h.1)) le_rfl)

theorem small_interval {a : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    ∃ δ ∈ Ioo (0:ℝ) 1, δ*a < x := by
  obtain ⟨δ,hδ,hl⟩ := exists_between (lt_min zero_lt_one (div_pos hx
    (by positivity : 0 < a+1)))
  obtain ⟨hu,hd⟩ := lt_min_iff.mp hl
  have he := (lt_div_iff₀ (by positivity : 0 < a+1)).mp hd
  exact ⟨δ,⟨hδ,hu⟩,by linarith⟩

theorem positive_rule (h : G.bounded B) (hf : G.finiteCount) (hr : G.Legal r)
    (hp : ∀ᵐ z ∂uniform.prod G.sample, G.play r z = expiry ∨ 0 < amount (G.play r z))
    (hδ : δ ∈ Ioo (0:ℝ) 1) :
    δ*(1-δ*G.count 0) ≤ ∫ z, elapsed (G.play r z) ∂uniform.prod G.sample := by
  have := sample_prob h
  have hi := (integrable_hit h 0 δ).const_mul δ
  have he : (∫ _ : ℝ × Sample, δ ∂uniform.prod G.sample) ≤
      ∫ z, elapsed (G.play r z) + δ*hit G 0 δ z ∂uniform.prod G.sample := by
    refine integral_mono_ae (integrable_const _) ((elapsed_int h hr).add hi) ?_
    filter_upwards [elapsed_range h r,hp] with z hz hp'
    change δ ≤ elapsed (G.play r z) + δ*hit G 0 δ z
    rcases le_or_gt δ (elapsed (G.play r z)) with hl|hl
    · exact hl.trans (le_add_of_nonneg_right (mul_nonneg hδ.1.le (hit_nonneg _ _ _ _)))
    rcases hp' with he'|ha
    · rw [he'] at hl
      norm_num [elapsed,expiry] at hl
      exact (hδ.2.not_gt hl).elim
    · rw [hit_eq_one hδ le_rfl hl ha,mul_one]
      exact le_add_of_nonneg_left hz.1
  rw [integral_const,probReal_univ,one_smul,integral_add (elapsed_int h hr) hi,
    integral_const_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left (hit_mean h le_rfl hf hδ) hδ.1.le]

end Duration

theorem duration_lower (h : G.bounded B) (hJ : 0 < G.J) (hb : G.bonus = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0:ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ (S : Set ℕ) (s : ℝ), s ∈ Ioc (0:ℝ) 1 → s₀ ≤ s →
      let F := G.subset S s
      ∀ r : Policy, F.Legal r → G.J*s₀/2 ≤ F.value r →
        d ≤ ∫ z, elapsed (F.play r z) ∂uniform.prod F.sample := by
  let x := G.J*s₀/8
  have hx : 0 < x := div_pos (mul_pos hJ hs₀.1) (by norm_num)
  have hc := h.2.2.2.2.2 x hx
  obtain ⟨δ,hδ,he⟩ := Duration.small_interval
    (mul_nonneg h.1 (show 0 ≤ G.count x from measureReal_nonneg)) hx
  have hd := add_pos_of_nonneg_of_pos (div_nonneg h.1 hδ.1.le) hJ
  refine ⟨(G.J*s₀/4)/(B/δ+G.J),div_pos (div_pos (mul_pos hJ hs₀.1) (by norm_num)) hd,?_⟩
  intro S s hs _ F r hr hv
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hF : F.bounded B := bounded_subset h S hs'
  have hu := Duration.value_upper hF hb hr hx hδ
  have hsmall : B * (δ * F.count x) ≤ x := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (count_subset S hs' hc) hδ.1.le) h.1).trans ?_
    linarith only [he]
  have hj : F.J ≤ G.J := mul_le_of_le_one_left h.2.1 hs.2
  have ht := integral_nonneg_of_ae ((elapsed_range hF r).mono fun _ hz => hz.1)
  apply (div_le_iff₀ hd).mpr
  unfold x at hu hsmall
  linarith only [hv,hu,hsmall,mul_le_mul_of_nonneg_right hj ht]

theorem duration_lower_finite (h : G.bounded B) (hf : G.finiteCount) :
    ∃ d : ℝ, 0 < d ∧ ∀ (S : Set ℕ) (s : ℝ), s ∈ Ioc (0:ℝ) 1 →
      let F := G.subset S s
      ∀ r : Policy, F.Legal r →
        (∀ᵐ z ∂uniform.prod F.sample, F.play r z = expiry ∨ 0 < amount (F.play r z)) →
        d ≤ ∫ z, elapsed (F.play r z) ∂uniform.prod F.sample := by
  obtain ⟨δ,hδ,he⟩ := Duration.small_interval (show 0 ≤ G.count 0 from measureReal_nonneg)
    zero_lt_one
  refine ⟨δ*(1-δ*G.count 0),mul_pos hδ.1 (sub_pos.mpr he),?_⟩
  intro S s hs F r hr hp
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hF : F.bounded B := bounded_subset h S hs'
  have hf' : F.finiteCount := (G.intensity_subset S hs' _).trans_lt hf
  refine le_trans ?_ (Duration.positive_rule hF hf' hr hp hδ)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (count_subset S hs' hf) hδ.1.le) _) hδ.1.le

end Sharp.Game
