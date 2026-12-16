module

public import ProphetSecretary.Proofs.Windows.StripAreaData
public import ProphetSecretary.Proofs.Windows.StripEarlySurvival
import all ProphetSecretary.Proofs.Windows.StripChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The survival estimate on the fine grid in win-num.tex. Integrating
against the common clock allows one Euler step to use only the survival
value at the left endpoint. The updates follow inputs/secretary/windows/verify.cpp. -/

@[expose] public section
open Real MeasureTheory Set
namespace Sharp.Windows.Strip.Early
open Profile StripChord

variable {n : ℕ} {A : System n} {D : Fin n} {d q β l : ℝ} {g L : ℤ} {i : ℕ}

theorem euler (h : A.base)
    (hs : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → A.S t - A.S s ≤ ∫ u in s..t, 1 + l*A.S u)
    {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) (he : y-x = 1/4000) :
    A.S (A.time y) ≤ A.S (A.time x) + A.g/4000*(1/A.S (A.time x)+l) := by
  have ht := time_mono h hx hy (by linarith only [he])
  have ht0 := time_nonneg h hx
  have hc := (S_cont h).intervalIntegrable (μ := volume)
  have heq : (∫ u in A.time x..A.time y, A.S u) = A.g/4000 := by
    rw [← intervalIntegral.integral_interval_sub_left (hc 0 _) (hc 0 _)]
    change clock A (A.time y) - clock A (A.time x) = _
    rw [(time_spec h hy).2,(time_spec h hx).2,← mul_sub,he]
    ring
  have hm := intervalIntegral.integral_mono_on ht
    ((intervalIntegrable_const (c := (1:ℝ))).add ((hc _ _).const_mul l))
    ((hc _ _).const_mul (1/A.S (A.time x)+l)) (fun u hu => by
      have hu' := S_mono h ht0 (ht0.trans hu.1) hu.1
      rw [add_mul,one_div,inv_mul_eq_div]
      exact add_le_add ((one_le_div (Spos h ht0)).mpr hu') le_rfl)
  rw [intervalIntegral.integral_const_mul,heq,mul_comm] at hm
  exact sub_le_iff_le_add'.mp ((hs ht0 ht).trans hm)

private theorem update_mono {x y g l : ℝ} (hg : g ≤ 0.75) (hx : 1-g ≤ x) (hxy : x ≤ y) :
    x + g/4000*(1/x+l) ≤ y + g/4000*(1/y+l) := by
  have hx' : 1/4 ≤ x := by linarith only [hg,hx]
  have px : 0 < x := by linarith only [hx']
  have py := px.trans_le hxy
  have hr : g ≤ 4000*x*y := by
    have hh := mul_le_mul hx' (hx'.trans hxy) (by norm_num) px.le
    linarith only [hg,hh]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hr)]

def advance (g L v : ℤ) : ℤ :=
  min S (v + up (up (g*(up (S*S) v + L)) S) 4000)

def surv (g L : ℤ) : ℕ → ℤ
  | 0 => S-g
  | i+1 => advance g L (surv g L i)

def early (g L : ℤ) (i : ℕ) : ℤ := if i = 0 then 0 else g*S / surv g L i

private theorem round_increment {v : ℤ} (hg : 0 ≤ (g:ℝ)/S) (hv : (0:ℝ) < v) :
    (g:ℝ)/S/4000*(1/((v:ℝ)/S)+(L:ℝ)/S) ≤
      (up (up (g*(up (S*S) v + L)) S) 4000:ℝ)/S := by
  have hp := S_pos
  have hr : 1/((v:ℝ)/S) ≤ (up (S*S) v:ℝ)/S := by
    have hh := round_up (S*S) v hv
    rw [Int.cast_mul] at hh
    apply (le_div_iff₀ hp).mpr
    exact le_trans (le_of_eq (by field_simp)) hh
  have hm := round_up (g*(up (S*S) v+L)) S hp
  rw [Int.cast_mul,Int.cast_add] at hm
  have hd := round_up (up (g*(up (S*S) v+L)) S) 4000 (by norm_num)
  rw [Int.cast_ofNat] at hd
  calc
    _ ≤ (g:ℝ)/S/4000*((up (S*S) v:ℝ)/S+(L:ℝ)/S) :=
      mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (div_nonneg hg (by norm_num))
    _ = ((g:ℝ)*((up (S*S) v:ℝ)+L)/S)/4000/S := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 4000)).trans hd) hp.le

theorem surv_bound (h : A.base)
    (hs : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      A.S t - A.S s ≤ ∫ u in s..t, 1 + (L:ℝ)/S*A.S u)
    (hg : A.g = (g:ℝ)/S) (hsmall : A.g ≤ 0.75) (hi : i ≤ 4000) :
    A.S (A.time ((i:ℝ)/4000)) ≤ (surv g L i:ℝ)/S := by
  induction i with
  | zero =>
    rw [Nat.cast_zero,zero_div,time_zero h,h.2.2.2.2,hg,surv,Int.cast_sub,
      sub_div,div_self S_pos.ne']
  | succ i ih =>
    have hj := Nat.le_of_succ_le hi
    have hu := time_nonneg h (tick_mem hj)
    have hv := ih hj
    have hp := S_pos
    have hx : (0:ℝ) < surv g L i :=
      (div_pos_iff_of_pos_right hp).mp ((Spos h hu).trans_le hv)
    rw [surv,advance,Int.cast_min,le_div_iff₀ hp]
    refine le_min (mul_le_of_le_one_left hp.le (S_bounds h (time_nonneg h (tick_mem hi))).2) ?_
    rw [← le_div_iff₀ hp,Int.cast_add,add_div]
    refine (euler h hs (tick_mem hj) (tick_mem hi) (by push_cast; ring)).trans ?_
    refine (update_mono hsmall (S_bounds h hu).1 hv).trans ?_
    rw [hg]
    exact add_le_add le_rfl (round_increment (hg ▸ h.2.2.1.1.le) hx)

theorem early_bound (h : A.base)
    (hs : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      A.S t - A.S s ≤ ∫ u in s..t, 1 + (L:ℝ)/S*A.S u)
    (hg : A.g = (g:ℝ)/S) (hsmall : A.g ≤ 0.75) (hi : i ≤ 4000) :
    (early g L i:ℝ)/S ≤ A.F ((i:ℝ)/4000) := by
  rw [early]
  split
  · rw [Int.cast_zero,zero_div]
    exact (F_pos h (tick_mem hi)).le
  have hp := S_pos
  have hz := Spos h (time_nonneg h (tick_mem hi))
  have hv := surv_bound h hs hg hsmall hi
  have hx : (0:ℝ) < surv g L i :=
    (div_pos_iff_of_pos_right hp).mp (hz.trans_le hv)
  have he : (↑(g*S / surv g L i):ℝ) * (surv g L i:ℝ) ≤ (g:ℝ)*S := by
    exact_mod_cast Int.ediv_mul_le (g*S) (Int.cast_ne_zero.mp hx.ne')
  refine le_trans ?_ (div_le_div_of_nonneg_left h.2.2.1.1.le hz hv)
  rw [hg]
  field_simp
  exact he.trans_eq (mul_comm _ _)

theorem early_le (ha : A.hypotheses D d q β) (hg : A.g = (g:ℝ)/S)
    (hs : A.g ≤ 0.75) (hL : -log q ≤ (L:ℝ)/S) (hi : i ≤ 4000) :
    (early g L i:ℝ)/S ≤ A.F ((i:ℝ)/4000) :=
  early_bound ha.1 (fun hx hy => survival ha hL hx hy) hg hs hi

theorem early_if_le {enabled : Bool} (ha : A.hypotheses D d q β) (hg : A.g = (g:ℝ)/S)
    (hs : A.g ≤ 0.75) (hL : enabled = true → -log q ≤ (L:ℝ)/S) (hi : i ≤ 4000) :
    (↑(if enabled then early g L i else (0:ℤ)):ℝ)/S ≤ A.F ((i:ℝ)/4000) := by
  split
  · next h => exact early_le ha hg hs (hL h) hi
  rw [Int.cast_zero,zero_div]
  exact (F_pos ha.1 (tick_mem hi)).le

end Sharp.Windows.Strip.Early
