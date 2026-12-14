module

public import ProphetSecretary.Proofs.Prices.ConditionalCutoff
public import ProphetSecretary.Proofs.Prices.AreaBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The cutoff and the zero-mean coefficient in ran.tex:943–953. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional
open PS

variable {E : Normal}

theorem sigma_bounds (h : E.valid) :
    0 ≤ (data E).σ E.a ∧ (data E).σ E.a / 2 ≤ (data E).Z := by
  obtain ⟨hq,hq'⟩ := Area.q_range h
  have ha : 0 < E.a := a_pos h
  have hd : 0 < 1 + E.q := by positivity
  have he : (data E).σ E.a = 2*pos (E.a-E.Mo)/(1+E.q) := by
    rw [Data.σ,Area.q_eq h,show (data E).a = E.a from rfl,min_self,
      show pos (E.a - max E.a (data E).Mo) = 0 from
        max_eq_right (sub_nonpos.mpr (le_max_left _ _)),add_zero]
    rfl
  have hs : 0 ≤ (data E).σ E.a := by
    rw [he]
    exact div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hd.le
  refine ⟨hs,?_⟩
  have hp : pos (E.a-E.Mo) ≤ E.q*E.a :=
    max_le (by linarith only [(Area.Mo_bounds h).1]) (mul_pos hq ha).le
  have ht := (eq_div_iff hd.ne').mp he
  rw [Data.Z,Area.q_eq h,show (data E).a = E.a from rfl,le_div_iff₀ hd]
  linarith only [ht,hp,mul_nonneg (sub_nonneg.mpr hq'.le) hs]

theorem T_nonneg (h : E.valid) : 0 ≤ 1/E.q - 1 := by
  obtain ⟨hq,hq'⟩ := Area.q_range h
  exact sub_nonneg.mpr ((le_div_iff₀ hq).mpr (by simpa using hq'.le))

theorem mean_zero (h : E.valid) :
    E.a/2-(data E).Z-(1/E.q-1)*((data E).Z/2-(data E).σ E.a/12) = 0 := by
  have hq := (Area.q_range h).1
  rw [Data.Z,Area.q_eq h,show (data E).a = E.a from rfl]
  field_simp
  ring

theorem gen_bound (h : E.valid) {S : Set ℕ} (hS : S ⊆ E.ordinary.active)
    {ξ : ℝ} (hξ : ξ ∈ Ioc 0 1) :
    (shifted E).generating S ξ 1 ≤ 1+(1/E.q-1) := by
  have := show IsFiniteMeasure E.G.ν from ⟨(First.stream_pos (Cutoff.unit h)).1⟩
  have := show IsFiniteMeasure E.ordinary.ν from ⟨(First.stream_pos (unit h)).1⟩
  have hr := First.reach_prob (S:=E.ordinary.active) (unit h) (Subset.refl _) (right_mem_Ioc.mpr zero_lt_one)
    (labels h) (left_mem_Icc.mpr zero_le_one)
  have he : (shifted E).G.subset E.ordinary.active 1 = E.ordinary := by
    simp [shifted,Game.subset]
  have hz : (shifted E).generating E.ordinary.active 1 0 = 1 := by simp [Normal.generating]
  rw [he,sub_zero,First.reach_law (Area.obound h) (right_mem_Icc.mpr zero_le_one),hz,mul_one] at hr
  have hi : ((shifted E).generating E.ordinary.active 1 1)⁻¹ = E.q := by
    rw [Normal.q_eq h.2.2.2.1,← hr]
    simp only [one_mul]
    rfl
  rw [← hi,one_div,inv_inv,add_sub_cancel]
  exact First.generating_mono (unit h) (Subset.refl _) (right_mem_Ioc.mpr zero_lt_one)
    (labels h) hS hξ (right_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

end Sharp.Prices.Conditional
