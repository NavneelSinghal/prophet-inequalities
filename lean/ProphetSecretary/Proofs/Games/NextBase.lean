module

public import ProphetSecretary.Proofs.Games.NextReward

/-! Initial bound for the finite stopping recursion. With no arrivals
both policies wait until expiry. Otherwise the allowance covers the
whole possible reward, including the running reward. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B : ℝ}

theorem draw_ae (h : G.bounded B) (hν : G.ν univ < ⊤) :
    ∀ᵐ w ∂Next.law G, ∀ e ∈ offers G w, e.1 ∈ Ioc (0:ℝ) 1 ∧ amount e ∈ Icc 0 B := by
  have := clocks_prob h
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have pair (μ : Law) [IsProbabilityMeasure μ] (hx : ∀ᵐ x ∂μ, x ∈ Icc 0 B) :
      ∀ᵐ p ∂uniform.prod μ, p.1 ∈ Ioc (0:ℝ) 1 ∧ p.2 ∈ Icc 0 B :=
    ((measurePreserving_fst (ν := μ)).quasiMeasurePreserving.ae ht).and
      ((measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae hx)
  have hl (i : ℕ) (hi : i ∈ G.active) : ∀ᵐ w ∂Next.law G,
      (w.1 i).1 ∈ Ioc (0:ℝ) 1 ∧ (w.1 i).2 ∈ Icc 0 B := by
    obtain ⟨⟨hp,hn,_⟩,hu⟩ := h.2.2.1 i hi
    have mp := (measurePreserving_eval_infinitePi G.clocks i).comp
      (measurePreserving_fst (ν := batchLaw G.ν))
    rw [show G.clocks i = uniform.prod (G.law i) by simp [clocks,hi]] at mp
    exact mp.quasiMeasurePreserving.ae (pair _ (hn.and hu))
  have hs (j : ℕ) : ∀ᵐ w ∂Next.law G,
      (w.2.2 j).1 ∈ Ioc (0:ℝ) 1 ∧ (w.2.2 j).2 ∈ Icc 0 B := by
    have mp : MeasurePreserving (fun w : Draw => w.2.2 j) (Next.law G)
        (uniform.prod (normalize G.ν)) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => uniform.prod (normalize G.ν)) j).comp
        (measurePreserving_snd.comp measurePreserving_snd)
    exact mp.quasiMeasurePreserving.ae (pair _ (normalized_ae h.2.2.2.1 ⟨le_rfl,h.1⟩))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hl i)),ae_all_iff.mpr hs] with w hw hb
  rintro _ (⟨i,hi,rfl⟩|⟨_,⟨j,_,rfl⟩,rfl⟩)
  · exact hw i hi
  · exact hb j

theorem base (h : G.bounded B) (hb : G.bonus = 0) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    {K : ℝ} (hK : B + G.J ≤ K) (r : Policy) (u : ℝ) :
    mean G (reward G r u) ≤ mean G (upper G K 0) := by
  apply lintegral_mono_ae
  filter_upwards [draw_ae h hν] with w hw
  rcases (offers G w).eq_empty_or_nonempty with he | he
  · simp [he,upper,allowance,reward,eligible]
  have hp := (Set.ncard_pos (offers_finite ha w)).mpr he
  rw [upper,allowance,ite_eq_left hp]
  refine le_trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hK)) (le_add_self)
  unfold first
  split_ifs with hu
  · have hm := (hw _ hu.exists.choose_spec.1.1).2.2
    rw [score,hb,zero_mul,add_zero]
    exact add_le_add hm (mul_le_of_le_one_right h.2.1 (min_le_left _ _))
  · rw [score_expiry,hb,add_zero]
    exact le_add_of_nonneg_left h.1

end Sharp.PS.Next
