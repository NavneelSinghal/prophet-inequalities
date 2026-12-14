module

public import ProphetSecretary.Proofs.Fixed.RankData
public import ProphetSecretary.Proofs.Fixed.GainBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}

theorem mean_bounds (h : F.base) {A : ℝ} (hc : F.bounded A) :
    ∀ i ∈ F.labels, F.e i ∈ Icc 0 A := by
  intro i hi
  have hp := (success_mem h hi).1
  have ho := (h.1.1.1.choose_spec.2.2.1 i hi.1).1
  have := ho.1
  have he : (∫ x, x ∂F.E.G.law i) = ∫ x in Ioi 0, x ∂F.E.G.law i := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ho.2.1.mono fun x hx => ?_)
    rcases hx.eq_or_lt with hn|hn
    · simp [← hn]
    · rw [indicator_of_mem (show x ∈ Ioi 0 from hn)]
  have he' : ∀ᵐ x ∂(F.E.G.law i).restrict (Ioi 0), x ∈ Icc F.d (A+F.d) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards [(h.2.2.2.2.2.2.2.2.2.2 i hi).2.1,hc i hi] with x hx hx' hpos
    exact ⟨(hx.resolve_left (ne_of_gt hpos)).le, sub_le_iff_le_add.mp hx'⟩
  have hlo := integral_mono_ae (integrable_const F.d) ho.2.2.integrableOn
    (he'.mono fun _ hx => hx.1)
  have hhi := integral_mono_ae ho.2.2.integrableOn (integrable_const (A+F.d))
    (he'.mono fun _ hx => hx.2)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hlo hhi
  rw [Reduction.e,Normal.mean,he]
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hp).mpr hlo),
    sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr hhi)⟩

theorem cap_bound (h : F.base) (hc : F.bounded (H F)) : H F ∈ Icc 0 1 := by
  constructor
  · have hn : F.labels.Nonempty := by
      by_contra! hne
      have hs := Copy.total_real h univ
      rw [Copy.total_mass h] at hs
      have : IsEmpty F.labels := by rw [hne]; infer_instance
      rw [tsum_empty] at hs
      exact (Gain.l_pos h).ne' hs
    obtain ⟨i,hi⟩ := hn
    have hh := mean_bounds h hc i hi
    exact hh.1.trans hh.2
  · have hl := h.2.2.2.2.2.2.1.2
    have hex : (0.49:ℝ) ≤ exp (-F.l) := by
      have he : (0.837:ℝ) ≤ exp (-F.l/4) := by linarith [add_one_le_exp (-F.l/4)]
      have hh := pow_le_pow_left₀ (by norm_num) he 4
      rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(-F.l/4) = -F.l by push_cast; ring] at hh
      exact le_trans (by norm_num) hh
    unfold H cap Hcap success
    generalize u F.l F.a / (1 - F.l*0) = w
    rw [div_le_iff₀ (by linarith)]
    linarith [le_max_left (0.72 * exp (-F.l)) w]

theorem bounded (h : F.base) (hc : F.bounded (H F)) : F.bounded (F.G * H F) :=
  fun i hi => (hc i hi).mono fun _ hy => hy.trans
    (le_mul_of_one_le_left (cap_bound h hc).1 h.2.2.2.2.2.2.2.2.1)

end Sharp.Fixed.Rank
