module

public import ProphetSecretary.Proofs.Windows.StripStarBase
public import ProphetSecretary.Proofs.Windows.DeductCut
import all ProphetSecretary.Proofs.Windows.DeductCut
import Mathlib.Tactic.Linarith

/-! The two time tests in inputs/secretary/windows/verify.cpp locate the end of the constant
tail cut. This argument assumes the profile inequalities alone, so it can
be used while proving the kernel clause of Test.covers. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.StripDP.Star
open Single Variation
variable {n : ℕ} {A : System n} {p : Weights} {F G : Fn}
  {t g θ Y Y₀ Y₁ : ℝ} {u : Cut}

theorem between_interp (hb : p.between g F) (hθ : θ ∈ unit) :
    p.between g (p.interp F θ) := by
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := hb y hy
  have hn := sub_nonneg.mpr h₂
  exact ⟨h₁,le_add_of_nonneg_right (mul_nonneg hθ.1 hn),
    (add_le_add_right (mul_le_of_le_one_left hn hθ.2) _).trans
      ((add_sub_cancel _ _).le.trans h₃)⟩

/-- Under a constant tail, the elapsed time equals the integral of the
reciprocal remaining factor, including the zero-time case. -/
theorem time_eq {M : ℝ} (hs : Slice (fun _ => 1) G M t u) : theta G (u.Y t) = t := by
  rw [theta,← hs.subst_zero (fun y => 1 / ζ G 1 (u.Y t) y) (right_mem_Icc.mpr hs.ht.1)]
  trans ∫ _ in (0:ℝ)..t, (1:ℝ)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.ht.1]
    intro x hx
    dsimp only
    rw [← Deduct.constant_slope hs hx,div_mul_cancel₀ _ (hs.state.pos hx).ne']
  · simp

theorem upper_pos (hp : p.valid g) (hg : 0 < g) (hb : p.between g F)
    (h1 : Y₁ ∈ unit) (hz : 0 < ζ p.U 1 Y₁ 0) : Positive p.U 1 Y₁ := by
  have hu (v) (hv : v ∈ unit) : 0 < p.U v := by
    obtain ⟨h₁,h₂,h₃⟩ := hb v hv
    exact hg.trans_le (h₁.trans (h₂.trans h₃))
  have hm := zeta_mono hp.2.1.1 (fun v hv => (hu v hv).le) zero_le_one h1
  exact ⟨hp.2.1.1,zero_le_one,h1,hu,
    fun _ hv => hz.trans_le (hm (left_mem_Icc.mpr h1.1) hv hv.1)⟩

theorem locate (hp : p.valid g) (hg : 0 < g) (hb : p.between g G) (hy : Positive G 1 Y)
    (he : theta G Y = t) (h0 : Y₀ ∈ Icc 0 Y₁) (h1 : Positive p.U 1 Y₁)
    (hl : theta p.U Y₀ ≤ t) (hr : t ≤ theta p.L Y₁) :
    Y ∈ Icc Y₀ Y₁ ∧ Positive p.L 1 Y₀ := by
  have hL (v) (hv : v ∈ unit) : 0 < p.L v := hg.trans_le (hb v hv).1
  have hlu (v) (hv : v ∈ unit) : p.L v ≤ p.U v := (hb v hv).2.1.trans (hb v hv).2.2
  have hu₀ := positive_of_le h1.cont h1.pos h1 (fun _ _ => le_rfl) h0
  have hl₁ := positive_of_le hp.1.1 hL h1 hlu (right_mem_Icc.mpr h1.hy.1)
  refine ⟨⟨?_,?_⟩,positive_of_le hp.1.1 hL h1 hlu h0⟩
  · exact le_of_not_gt fun h => (theta_lt hy hu₀ (fun v hv => (hb v hv).2.2) h).not_ge
      (hl.trans_eq he.symm)
  · exact le_of_not_gt fun h => (theta_lt hl₁ hy (fun v hv => (hb v hv).2.1) h).not_ge
      (he.le.trans hr)

theorem bracket (ha : A.base) (hp : p.valid A.g) (hb : p.between A.g A.F)
    (hθ : θ ∈ unit) (ht : t ∈ unit)
    (hu : u.solves (fun _ => 1) (p.interp A.F θ) t)
    (h0 : Y₀ ∈ Icc 0 Y₁) (h1 : Y₁ ∈ unit) (hz : 0 < ζ p.U 1 Y₁ 0)
    (hl : theta p.U Y₀ ≤ t) (hr : t ≤ theta p.L Y₁) :
    let G := p.interp A.F θ
    let Y := u.Y t
    p.between A.g G ∧ Positive G 1 Y ∧ Y ∈ Icc Y₀ Y₁ ∧
      Positive p.L 1 Y₀ ∧ Positive p.U 1 Y₁ := by
  have h := interp_data ha ⟨0,ha.1⟩ hp hb hθ
  have hd : Data (fun _ => 1) (p.interp A.F θ) (A.F 0) :=
    ⟨antitone_const,fun _ => ⟨zero_le_one,le_rfl⟩,h.cont,h.dec,h.range,h.pos⟩
  have hs : Slice (fun _ => 1) (p.interp A.F θ) (A.F 0) t u := ⟨hd,hd.state ht hu⟩
  have hb' := between_interp hb hθ
  have hp' := upper_pos hp ha.2.2.1.1 hb h1 hz
  obtain ⟨hm,hL⟩ := locate hp ha.2.2.1.1 hb' hs.positive (time_eq hs) h0 hp' hl hr
  exact ⟨hb',hs.positive,hm,hL,hp'⟩

end Sharp.Windows.StripDP.Star
