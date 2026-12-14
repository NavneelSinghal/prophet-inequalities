module

public import ProphetSecretary.Proofs.Windows.StripAreaClash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two-chord area test in tools/window_envelope.py CERT. Outside the
two new intervals use differences of the precomputed cumulative upper
areas. If the proposed ordinate were an upper bound, the total time
would be at most one, contrary to the hypothesis of the window test. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.StripChord
open Profile

variable {n : ℕ} {A : System n} {L U cum : ℕ → ℤ}
  {i j a b : ℕ} {u v : ℤ}

private theorem scaled_time (ha : A.base) (hij : i ≤ j) (hj : j ≤ 4000)
    (hu : A.F ((i:ℝ)/4000) ≤ (u:ℝ)/S) (hv : A.F ((j:ℝ)/4000) ≤ (v:ℝ)/S)
    (hz : zUp u v < V) :
    4000*(S:ℝ)*(A.time ((j:ℝ)/4000) - A.time ((i:ℝ)/4000)) ≤
      ((j:ℝ)-i)*(meanUpper u v:ℝ) := by
  have hx := tick_mem (hij.trans hj)
  have hy := tick_mem hj
  have he := integral_upper ha hx hy (tick_mono hij) hu hv hz
  rw [time_integral ha hx.1 (tick_mono hij) hy.2] at he
  have := S_pos
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4000*(S:ℝ))).trans_eq ?_
  field_simp

theorem cumulative (h : Coarse A L U) (hp : prepOK U cum = true)
    (hab : a ≤ b) (hb : b ≤ 100) :
    4000*(S:ℝ)*(A.time ((↑(40*b:ℕ):ℝ)/4000) - A.time ((↑(40*a:ℕ):ℝ)/4000)) ≤
      (cum b:ℝ)-cum a := by
  rw [prepOK,Bool.and_eq_true] at hp
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have hh := of_decide_eq_true (List.all_eq_true.mp hp.2 b
      (List.mem_range.mpr hb))
    have ht := scaled_time h.base (show 40*b ≤ 40*(b+1) by omega)
      (by omega) (h.hi b (by omega)) (h.hi (b+1) hb) hh.1
    have hw : (↑(40*(b+1):ℕ):ℝ) - ↑(40*b:ℕ) = 40 := by push_cast; ring
    rw [hw] at ht
    rw [hh.2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linarith only [ih (by omega),ht]

theorem area_sound (h : Coarse A L U) (hp : prepOK U cum = true)
    (hc : area U cum i v a b = true) :
    (v:ℝ)/S ≤ A.F ((i:ℝ)/4000) := by
  simp only [area,decide_eq_true_eq] at hc
  obtain ⟨hb,hab,hl,hr,hz₁,hz₂,hs⟩ := hc
  by_contra! hlt
  have ha := hab.le.trans hb
  have h₁ := cumulative h hp (Nat.zero_le a) ha
  have h₂ := scaled_time h.base hl (by omega) (h.hi a ha) hlt.le hz₁
  have h₃ := scaled_time h.base hr (by omega) hlt.le (h.hi b hb) hz₂
  have h₄ := cumulative h hp (b := 100) hb le_rfl
  rw [prepOK,Bool.and_eq_true] at hp
  have h₀ : cum 0 = 0 := of_decide_eq_true hp.1
  have h₅ := Int.cast_le (R := ℝ) |>.mpr hs
  rw [h₀] at h₁
  push_cast at h₁ h₂ h₃ h₄ h₅
  norm_num [time_zero h.base] at h₁ h₄
  have htime := mul_lt_mul_of_pos_left h.time (mul_pos (by norm_num : (0:ℝ) < 4000) S_pos)
  linarith only [htime,h₁,h₂,h₃,h₄,h₅]

end Sharp.Windows.StripChord
