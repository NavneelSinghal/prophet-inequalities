module

public import ProphetSecretary.Proofs.Windows.Supporting

/-! The maximum in win:edge and the per-label supporting inequality.
When the score event is certain, a zero weight suffices. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

def choices (y b : ℝ) (E : Fn) (r z : ℝ) : Set ℝ :=
  insert 0 {δ | 0 < δ ∧ (∀ t ∈ Icc 0 y, 0 < r * exp (-b*z*δ) - z*E t) ∧
    (∫ t in (0:ℝ)..y, 1/(r * exp (-b*z*δ) - z*E t)) ≤ 1 - δ}

def upper (y b : ℝ) (E : Fn) (r z : ℝ) := sSup (choices y b E r z)

lemma scaled_iff {y b r z δ : ℝ} {E : Fn} (hz : 0 < z) (hr : 0 < r) :
    δ ∈ choices y b E r z ↔ δ = 0 ∨ (0 < δ ∧ Live y b E z (z/r) (z*δ)) := by
  let f := fun t => r * exp (-b*z*δ) - z * E t
  have he (t : ℝ) : exp (-b * (z*δ)) - z/r*E t = f t / r := by
    unfold f
    rw [mul_assoc (-b),sub_div, mul_div_cancel_left₀ _ hr.ne',div_mul_eq_mul_div]
  have hi : (∫ t in (0:ℝ)..y, z/r/(f t/r)) = z * ∫ t in (0:ℝ)..y, 1/f t := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [div_div_div_cancel_right₀ hr.ne', mul_one_div]
  simp only [choices, mem_insert_iff, mem_ofPred, Live, he, div_pos_iff_of_pos_right hr, hi]
  have eq : z*δ + z*(∫ t in (0:ℝ)..y, 1/f t) ≤ z ↔
      (∫ t in (0:ℝ)..y, 1/f t) ≤ 1-δ := by
    rw [← mul_add, mul_le_iff_le_one_right hz, le_sub_iff_add_le', add_comm]
  rw [eq]

namespace Envelope
variable {y b k z r p v : ℝ} {E : Fn} (h : Envelope y b E)
include h

lemma greatest (hz : 0 < z) (hr : z ≤ r) (hk : safe E k) (he : P y b E z k = z/r) :
    IsGreatest (choices y b E r z) (max 0 (value y E z k / z)) := by
  have hr' := hz.trans_le hr
  have hv := h.value_live (z := z) hk
  rw [he] at hv
  constructor
  · rcases le_total (value y E z k / z) 0 with hle | hle
    · rw [max_eq_left hle]
      exact mem_insert _ _
    rw [max_eq_right hle, scaled_iff hz hr']
    rcases hle.eq_or_lt with heq | hlt
    · exact .inl heq.symm
    · exact .inr ⟨hlt, by rwa [mul_div_cancel₀ _ hz.ne']⟩
  · intro δ hδ
    rcases (scaled_iff hz hr').mp hδ with rfl | ⟨_,hδ⟩
    · exact le_max_left _ _
    · apply le_max_of_le_right
      rw [le_div_iff₀ hz,mul_comm]
      exact h.value_max hk (div_pos hz hr') he hδ

lemma upper_value (hz : 0 < z) (hr : z ≤ r) (hk : safe E k) (he : P y b E z k = z/r) :
    value y E z k ≤ z * upper y b E r z := by
  unfold upper
  rw [(h.greatest hz hr hk he).csSup_eq]
  exact le_trans (mul_div_cancel₀ _ hz.ne').ge (mul_le_mul_of_nonneg_left (le_max_right _ _) hz.le)

lemma support (hz : 0 ≤ z) (hzp : z ≤ p) (hp : p ≤ 1) (hv : Live y b E z p v) :
    ∃ w : ℝ, 0 ≤ w ∧ (0 < w → p < 1) ∧
      ∀ r ∈ Icc z 1, (0 < w → z < r) →
        v ≤ z * upper y b E r z + w * (xi (z/r) - xi p) := by
  rcases hz.eq_or_lt with rfl | hz
  · refine ⟨0,le_rfl,fun h => False.elim (lt_irrefl _ h), fun r _ _ => ?_⟩
    simp only [zero_mul,add_zero]
    have hi := intervalIntegral.integral_nonneg (μ := volume) h.height.1.le
      (f := fun t => p/(exp (-b*v) - p*E t)) (fun t ht => div_nonneg hzp (hv.1 t ht).le)
    exact (le_add_of_nonneg_right hi).trans hv.2
  obtain ⟨a,ha,hea⟩ := h.parameter hz hzp hp
  have hva := h.value_max ha (hz.trans_le hzp) hea hv
  have get (r : ℝ) (hr : r ∈ Icc z 1) :
      ∃ c, safe E c ∧ P y b E z c = z/r ∧ z ≤ P y b E z c := by
    have hr' := hz.trans_le hr.1
    have hzr := (le_div_iff₀ hr').mpr (mul_le_of_le_one_right hz.le hr.2)
    obtain ⟨c,hc,he⟩ := h.parameter hz hzr ((div_le_one hr').mpr hr.1)
    exact ⟨c,hc,he,hzr.trans_eq he.symm⟩
  rcases hp.eq_or_lt with h1 | hlt
  · refine ⟨0,le_rfl,fun h => False.elim (lt_irrefl _ h),?_⟩
    intro r hr _
    obtain ⟨c,hc,he,_⟩ := get r hr
    have hca := ((h.P_strict z).le_iff_le hc ha).mp (by
      rw [he,hea,h1]
      exact (div_le_one (hz.trans_le hr.1)).mpr hr.1)
    rw [zero_mul,add_zero]
    exact hva.trans ((sub_le_sub_left (h.J_mono hc ha hca) z).trans (h.upper_value hz hr.1 hc he))
  · have hg : 0 < gamma y b E z a := div_pos
      (mul_pos (sub_pos.mpr (hea.trans_lt hlt)) (h.D_pos ha)) (h.speed_pos ha)
    refine ⟨_,hg.le,fun _ => hlt,?_⟩
    intro r hr hwr
    obtain ⟨c,hc,he,hz'⟩ := get r hr
    have hs := h.supporting (z := z) (a := a) (c := c)
      ⟨ha,hzp.trans_eq hea.symm,hea.trans_lt hlt⟩
      ⟨hc,hz',he.trans_lt ((div_lt_one (hz.trans_le hr.1)).mpr (hwr hg))⟩
    unfold supported at hs
    rw [he,hea] at hs
    linarith only [hva,hs,h.upper_value hz hr.1 hc he]

end Envelope
end Sharp.Windows.Profile
