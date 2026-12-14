module

public import ProphetSecretary.WindowGrid
public import ProphetSecretary.Proofs.Windows.Single
import Mathlib.Tactic.Linarith

/-! For a constant tail the cut slope equals the remaining integral
factor. Substitution then gives the contribution in the new variable. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Sharp.Windows.Deduct
open Variation

variable {n : ℕ} {A : System n} {D : Fin n} {d q β : ℝ} {a : Test} {θ : ℝ}

private theorem star_mem (hav : a.valid) : a.star ∈ unit := by
  obtain ⟨_,_,_,_,hs,hq,hq',_⟩ := hav
  exact ⟨hs.1,hs.2.trans (hq.2.trans hq')⟩

private theorem constant_data (ha : A.hypotheses D d q β) (hav : a.valid)
    (hg : a.g = A.g) (hc : a.covers q A.F) (hθ : θ ∈ unit) :
    Data (fun _ => 1) (a.p.interp A.F θ) (A.F 0) := by
  have hp := hav.2.2.2.1
  have hb := hc.2.1
  rw [hg] at hp hb
  have h := interp_data ha.1 D hp hb hθ
  exact ⟨antitone_const,fun _ => ⟨zero_le_one,le_rfl⟩,h.cont,h.dec,h.range,h.pos⟩

theorem interp_cut (ha : A.hypotheses D d q β) (hav : a.valid)
    (hg : a.g = A.g) (hc : a.covers q A.F) (hθ : θ ∈ unit) :
    ∃ u : Cut, u.solves (fun _ => 1) (a.p.interp A.F θ) a.star := by
  have h := constant_data ha hav hg hc hθ
  obtain ⟨u,hu,_⟩ := h.exists_state (star_mem hav) (le_refl 0)
  exact ⟨u,hu.solves h⟩

private theorem constant_slope {G : Fn} {M t x : ℝ} {u : Cut}
    (s : Single.Slice (fun _ => 1) G M t u) (hx : x ∈ Icc 0 t) :
    u.w x = ζ G 1 (u.Y t) (u.Y x) := by
  have h := s.state
  have hi : IntervalIntegrable (fun z => rate (fun _ => 1) G u.w z * u.w z) volume 0 t :=
    (s.data.rate_int h.slope).mul_continuousOn (by
      rw [uIcc_of_le s.ht.1]
      exact h.w_cont s.data)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (subint hi le_rfl hx.1 hx.2) (subint hi hx.1 hx.2 le_rfl)
  rw [h.increment s.data,(s.data.restrict h hx).2.increment s.data,h.terminal,neg_zero,exp_zero] at he
  have heq : (∫ z in x..t, rate (fun _ => 1) G u.w z * u.w z) =
      ∫ y in u.Y x..u.Y t, G y := by
    rw [← s.subst G hx.1 hx.2 le_rfl]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro z hz
    simp [rate,h.primitive (show z ∈ Icc 0 t from ⟨hx.1.trans hz.1,hz.2⟩)]
  rw [heq] at he
  rw [ζ,one_mul]
  linarith only [he]

theorem interp_subst (ha : A.hypotheses D d q β) (hav : a.valid)
    (hg : a.g = A.g) (hc : a.covers q A.F) (hθ : θ ∈ unit) {u : Cut}
    (hu : u.solves (fun _ => 1) (a.p.interp A.F θ) a.star) :
    let G := a.p.interp A.F θ
    let Y := u.Y a.star
    Single.Positive G 1 Y ∧ exp (-A.F 0) ≤ ζ G 1 Y 0 ∧
      ∀ w : Fn, (∫ x in (0:ℝ)..a.star, w (u.Y x)) = ∫ y in (0:ℝ)..Y, w y / ζ G 1 Y y := by
  intro G Y
  have hd := constant_data ha hav hg hc hθ
  have ht := star_mem hav
  have s : Single.Slice (fun _ => 1) G (A.F 0) a.star u := ⟨hd,hd.state ht hu⟩
  refine ⟨s.positive,?_,?_⟩
  · have hx : (0:ℝ) ∈ Icc 0 a.star := left_mem_Icc.mpr ht.1
    have he := constant_slope s hx
    rw [s.state.zero] at he
    rw [← he,s.state.fixed hx,step,neg_zero,zero_sub,Real.exp_le_exp,neg_le_neg_iff]
    exact (hd.restrict s.state hx).1.2.trans
      (mul_le_of_le_one_left hd.pos.le ((sub_zero _).le.trans ht.2))
  · intro w
    rw [← s.subst_zero (fun y => w y / ζ G 1 Y y) (right_mem_Icc.mpr ht.1)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro x hx
    dsimp only [Y]
    rw [← constant_slope s hx,div_mul_cancel₀ _ (s.state.pos hx).ne']

end Sharp.Windows.Deduct
