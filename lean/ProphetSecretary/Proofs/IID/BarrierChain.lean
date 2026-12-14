module

public import ProphetSecretary.Proofs.IID.BarrierCheck
public import ProphetSecretary.Proofs.IID.BarrierStep
public import ProphetSecretary.Proofs.IID.BarrierBound
import Mathlib.Tactic.NormNum

/-! Each block preserves upper bounds at its endpoints. Only the two
values at the shared time have to agree when joining adjacent blocks. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Upper.Barrier

private theorem piece_le (l r : ℕ) (f T Y : Coeffs) (c : Cut)
    (hf : f.length ≤ 68) (hm : bern 21 (derivative f)) (hc : c.ok = true)
    {x : ℝ} (hx : x ∈ Icc 0 1) (ht : 0 ≤ readP T x) :
    gainPiece l r f (readP T x) (readP Y x) ≤ readP (prod [lenZ l r] (bound f T Y c)) x := by
  apply le_trans _ (prod_le _ _ hx)
  rw [readP_singleton,num_lenZ,gainPiece]
  exact mul_le_mul_of_nonneg_left (bound_le f T Y c hf (piece_strict hm).monotoneOn hc hx ht)
    (div_nonneg (Nat.cast_nonneg _) B_pos.le)

theorem gain_le (T Y : Coeffs) (c : Cuts) (hc : c.ok = true)
    (x : ℝ) (hx : x ∈ Icc 0 1) (ht : 0 ≤ readP T x) :
    Ranked.BellmanODE.gain stream (readP T x) (readP Y x) ≤ readP (gain T Y c) x := by
  simp only [Cuts.ok,Bool.and_eq_true] at hc
  rw [stream_gain,gain,readP_plus,readP_plus]
  exact add_le_add (add_le_add
    (piece_le 0 e₁ q0 T Y c.first (by decide) bern0 hc.1.1 hx ht)
    (piece_le e₁ e₂ q1 T Y c.second (by decide) bern1 hc.1.2 hx ht))
    (piece_le e₂ size q2 T Y c.third (by decide) bern2 hc.2 hx ht)

def Within (p : Point) (v w : ℝ → ℝ) : Prop :=
  v (num p.a) ≤ num p.v ∧ w (num p.a) ≤ num p.w

def Link (l r : Point) : Prop :=
  ∀ ⦃v w : ℝ → ℝ⦄, limiting stream v w → Within l v w → Within r v w

theorem Link.trans {l m r : Point} (a : Link l m) (b : Link m r) : Link l r :=
  fun _ _ h hl => b h (a h hl)

theorem step_link {p : Step} {l r : Point} (ht : p.test l r = true) : Link l r := by
  simp only [Step.test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨hp,ha⟩,hb⟩,hv⟩,hw⟩,hv'⟩,hw'⟩ := ht
  intro v w h hl
  obtain ⟨iv,iw⟩ := hl
  rw [← ha] at iv iw
  have he := p.safe hp gain_le h (iv.trans (num_le.mpr hv)) (iw.trans (num_le.mpr hw))
  rw [hb] at he
  exact ⟨he.1.trans (num_le.mpr hv'),he.2.trans (num_le.mpr hw')⟩

theorem checked {l r : Point} {s : List (Step × Point)} (h : Check l r s = true) :
    Link l r := by
  induction s generalizing l with
  | nil =>
    cases l
    cases r
    simp only [Check,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact fun _ _ _ a => a
  | cons p tail ih =>
    rcases p with ⟨p,m⟩
    rw [Check,Bool.and_eq_true] at h
    exact (step_link h.1).trans (ih h.2)

private theorem num_upper {a : ℤ}
    (h : a * 10^38 ≤ 144070484605476048294736829101710419568 * (D:ℤ)) :
    num a ≤ onlineUpper := by
  have hr : (a:ℝ) * 10^38 ≤ 144070484605476048294736829101710419568 * (D:ℝ) := by
    exact_mod_cast h
  have he : onlineUpper = 144070484605476048294736829101710419568 / 10^38 := by
    norm_num [onlineUpper]
  rw [he,num,div_le_div_iff₀ posD (by norm_num)]
  exact hr

theorem finish {r : Point} (h : Link ⟨0,0,0⟩ r) (ht : r.a = (D:ℤ))
    (hu : r.w * 10^38 ≤ 144070484605476048294736829101710419568 * (D:ℤ))
    {v w : ℝ → ℝ} (hl : limiting stream v w) : w 1 ≤ onlineUpper := by
  have hm := (h hl (by simp [Within,hl.1,hl.2.1])).2
  rw [ht,num_D] at hm
  exact hm.trans (num_upper hu)

end Sharp.IID.Upper.Barrier
