module

public import ProphetSecretary.Proofs.Windows.StripAreaData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A split is impossible if an existing lower bound exceeds the
reciprocal chord between the trial point and a coarse upper bound. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.StripChord

variable {n : ℕ} {A : System n}

private theorem position {i p t : ℝ} (hl : min i p ≤ t) (hu : t ≤ max i p) :
    |t-i| + |t-p| = |i-p| ∧ |t-p| * i + |t-i| * p = |i-p| * t := by
  rcases le_total i p with h|h
  · rw [min_eq_left h] at hl
    rw [max_eq_right h] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonpos (sub_nonpos.mpr hu),
      abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · rw [min_eq_right h] at hl
    rw [max_eq_left h] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

private theorem clash_bound (ha : A.base) {i p t u v w : ℝ}
    (hi : i/4000 ∈ unit) (hp : p/4000 ∈ unit)
    (hu : A.F (p/4000) ≤ u/S) (hv : A.F (i/4000) ≤ v/S)
    (hw : w/S ≤ A.F (t/4000)) (hl : min i p ≤ t) (hr : t ≤ max i p) (hne : p ≠ i) :
    w*(|t-i| *v + |t-p| *u) ≤ |i-p| *v*u := by
  have hd : 0 < |i-p| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨h₁,h₂⟩ := position hl hr
  let s := |t-i| / |i-p|
  have hs : s ∈ unit := ⟨div_nonneg (abs_nonneg _) hd.le,
    (div_le_one hd).mpr (by linarith only [h₁,abs_nonneg (t-p)])⟩
  have hs' : 1-s = |t-p| / |i-p| := by
    rw [sub_eq_iff_eq_add', ← add_div, h₁, div_self hd.ne']
  have he : (1-s)*(i/4000)+s*(p/4000) = t/4000 := by
    rw [hs']
    unfold s
    field_simp
    linarith only [h₂]
  have hc := chord_upper ha hi hp hv hu hs
  rw [he] at hc
  have hden := den_pos ((F_pos ha hi).trans_le hv) ((F_pos ha hp).trans_le hu) hs
  have h := (le_div_iff₀ hden).mp (hw.trans hc)
  rw [hs'] at h
  unfold s at h
  have := S_pos
  field_simp at h
  linarith only [h]

theorem clash_sound {L U : ℕ → ℤ} {i k a : ℕ} {v : ℤ}
    (h : Coarse A L U) (hi : i ≤ 4000) (hc : clash L U i v k a = true) :
    (v:ℝ)/S ≤ A.F ((i:ℝ)/4000) := by
  simp only [clash,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hk,hc⟩ := hc
  split at hc
  next he =>
    have hv : (v:ℝ) ≤ L k := by exact_mod_cast (of_decide_eq_true hc).le
    rw [he]
    exact (div_le_div_of_nonneg_right hv S_pos.le).trans (h.lo k hk)
  next =>
    obtain ⟨ha,hl,hr,hne,hbad⟩ := of_decide_eq_true hc
    by_contra! hlt
    have hh := clash_bound h.base (tick_mem hi)
      (tick_mem (show 40*a ≤ 4000 by omega)) (h.hi a ha) hlt.le (h.lo k hk)
      (by exact_mod_cast hl) (by exact_mod_cast hr) (by exact_mod_cast hne)
    exact hbad.not_ge (by exact_mod_cast hh)

end Sharp.Windows.StripChord
