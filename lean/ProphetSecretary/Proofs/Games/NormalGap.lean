module

public import ProphetSecretary.Proofs.Games.CalPrior
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A label which always pays at least d separates every other positive
support amount from d, uniformly in the source. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

variable {G : Game} {i j : ℕ} {d B : ℝ}

private theorem excess_le (hb : G.bounded B) (hi : i ∈ G.active)
    (hl : ∀ᵐ x ∂G.law i, d ≤ x) (hj : j ≠ i+1) (x : ℝ) :
    G.excess j x ≤ pos (x-d) := by
  have := sample_prob hb
  have hr : ∀ᵐ w ∂G.sample, d ≤ G.rivals j w := by
    filter_upwards [amounts_bounded hb,(mark_marginal hb i hi).quasiMeasurePreserving.ae hl]
      with w hu hw
    let e : Event := ((w.1 i).1,i+1,(w.1 i).2)
    have he : e ∈ G.events w := Or.inl ⟨i,hi,rfl⟩
    refine le_trans (show d ≤ amount e from hw) (le_csSup ⟨B,?_⟩
      (Or.inr ⟨e,⟨he,Or.inr hj.symm⟩,rfl⟩))
    rintro _ (rfl | ⟨a,ha,rfl⟩)
    · exact hb.1
    · exact hu a ha.1
  unfold excess
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (integrable_const (pos (x-d))) ?_).trans_eq (by simp)
  filter_upwards [hr] with w hw
  exact max_le_max (sub_le_sub_left hw x) le_rfl

theorem separation (h : G.Extremal) (hc : G.calibrated)
    (hr : ∀ j ∈ G.indices, ∀ x > 0, 0 < G.R 0 x ∧ G.R 0 x ≤ G.R j x)
    (hpos : 0 < c) (hi : i ∈ G.active) (hd : 0 < d)
    (hl : ∀ᵐ x ∂G.law i, d ≤ x) :
    ∃ a > d, ∀ j ∈ G.indices, j ≠ i+1 → ∀ x > 0, supports (G.marks j) x → a ≤ x := by
  obtain ⟨B,hb⟩ := h.1.1
  have ha := Cal.A_deriv hb h.1.2.1 h.2.1
  have hcont (j : ℕ) : Continuous (G.A j) :=
    continuous_iff_continuousAt.mpr fun x => (ha j x).continuousAt
  have hzero (j : ℕ) := (Cal.A_zero hb h.1.2.1 j).1
  have hmono : StrictMonoOn (G.A 0) (Ici 0) := by
    intro u hu v _ huv
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (G.A 0) (G.R 0) huv
      (hcont 0).continuousOn (fun x _ => ha 0 x)
    have hp := (hr 0 (Or.inl rfl) x (lt_of_le_of_lt hu hx.1)).1
    rw [eq_div_iff (sub_pos.mpr huv).ne'] at he
    exact sub_pos.mp (he ▸ mul_pos hp (sub_pos.mpr huv))
  have hA (x : ℝ) (hx : 0 < x) : 0 < G.A 0 x := by
    simpa only [hzero] using hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) hx.le hx
  refine ⟨d + G.A 0 d/c,lt_add_of_pos_right _ (div_pos (hA d hd) hpos),?_⟩
  intro j hj hji x hx hs
  have hcomp : G.A 0 x ≤ G.A j x := by
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (fun t => G.A j t - G.A 0 t)
      (fun t => G.R j t - G.R 0 t) hx ((hcont j).sub (hcont 0)).continuousOn
      (fun t _ => (ha j t).fun_sub (ha 0 t))
    simp only [hzero,sub_zero] at he
    rw [eq_div_iff hx.ne'] at he
    exact sub_nonneg.mp (he ▸ mul_nonneg (sub_nonneg.mpr (hr j hj y hy.1).2) hx.le)
  have hg : G.gap j x ≤ 0 := by
    rcases hj with rfl|⟨k,hk,rfl⟩
    · exact ((hc.2.1 x hx.le).2 hx hs).le
    · exact ((hc.1 k hk).2.1 x hs).le.trans (hc.1 k hk).2.2.1
  have hu := hcomp.trans ((sub_nonpos.mp hg).trans
    (mul_le_mul_of_nonneg_left (excess_le hb hi hl hji x) hpos.le))
  have hdx : d < x := by
    by_contra! hxd
    rw [pos,max_eq_right (sub_nonpos.mpr hxd),mul_zero] at hu
    exact (hA x hx).not_ge hu
  rw [pos,max_eq_left (sub_nonneg.mpr hdx.le)] at hu
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀' hpos]
  exact (hmono hd.le hx.le hdx).le.trans hu

end Sharp.PS.Normalize
