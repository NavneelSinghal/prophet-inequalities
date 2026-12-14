module

public import ProphetSecretary.Proofs.FO.SmallTaylor
public import ProphetSecretary.Proofs.FO.SmallSlack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.FO.Small
open Loss


/-! Cell masses for free-order.tex:1988–1999 and small.py:aggregate.
Each quotient in the integer computation is rounded outwards. Natural
subtraction implements the lower clamp at zero. -/

namespace Mass

theorem floor_le (a b : ℕ) (hb : 0 < b) : ((a/b : ℕ) : ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_ceil (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ceilDiv a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mpr
  exact ceilDiv_bound _ _ hb

theorem sub_lower (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : (a:ℝ) - b ≤ x) :
    ((a-b:ℕ):ℝ) ≤ x := by
  rcases le_total b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · rwa [Nat.sub_eq_zero_of_le hab,Nat.cast_zero]

theorem sub_upper (a b : ℕ) : (a:ℝ) - b ≤ ((a-b:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a-b+b by omega)

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem N_pos : 0 < (N:ℝ) := by norm_num [N]

theorem lo_eq : (gLo:ℝ)/S = 0.74544032 := by norm_num [gLo,S]
theorem hi_eq : (gHi:ℝ)/S = 0.74544034 := by norm_num [gHi,S]

private theorem endpoint_eq (i : ℕ) (e : ℝ) :
    (1+grid.x i) * e = ((N:ℝ)+i) * e / N := by
  change (1+(i:ℝ)/N)*e = _
  have := N_pos
  field_simp

theorem tLo_le_of {i : ℕ} (he : S*exp (-(grid.x i)) ≤ expHi i) :
    (tLo i : ℝ)/S ≤ t₀ (grid.x i) := by
  apply (div_le_iff₀ S_pos).mpr
  refine sub_lower _ _ (mul_nonneg (Cert.t₀_bounds (grid_nn i)).1
    S_pos.le) ?_
  have h := le_ceil ((N+i)*expHi i) N (by decide)
  push_cast at h
  rw [← endpoint_eq] at h
  have hx := grid_nn i
  have hh := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+grid.x i)).trans h
  unfold t₀
  linarith only [hh]

theorem tHi_ge_of {i : ℕ} (he : (expLo i:ℝ) ≤ S*exp (-(grid.x i))) :
    t₀ (grid.x i) ≤ (tHi i : ℝ)/S := by
  apply (le_div_iff₀ S_pos).mpr
  refine le_trans ?_ (sub_upper _ _)
  have h := floor_le ((N+i)*expLo i) N (by decide)
  push_cast at h
  rw [← endpoint_eq] at h
  have hx := grid_nn i
  have hh := h.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+grid.x i))
  unfold t₀
  linarith only [hh]

private theorem p_eq {g t : ℕ} (hg : g < S) (ht : t ≤ S) :
    0 < S^2 - g*t ∧
    ((g*S^2:ℕ):ℝ) / ((S^2-g*t : ℕ):ℝ) = S * kernelP (g/S) (t/S) := by
  have hd : g*t < S^2 := by
    rw [sq]
    exact (Nat.mul_le_mul_left g ht).trans_lt (Nat.mul_lt_mul_of_pos_right hg (by decide))
  refine ⟨Nat.sub_pos_of_lt hd, ?_⟩
  rw [Nat.cast_sub hd.le]
  push_cast
  have hS := S_pos
  unfold kernelP
  rw [div_mul_div_comm,show 1 - (g:ℝ)*t / ((S:ℝ)*S) =
      ((S:ℝ)^2 - (g:ℝ)*t) / ((S:ℝ)*S) by field_simp,div_div_eq_mul_div]
  rw [← mul_div_assoc]
  congr 1
  field_simp

theorem p_bounds {g t : ℕ} (hg : g < S) (ht : t ≤ S) :
    (pLo g t:ℝ) ≤ S * kernelP (g/S) (t/S) ∧ S * kernelP (g/S) (t/S) ≤ pHi g t := by
  obtain ⟨hd,he⟩ := p_eq hg ht
  rw [← he]
  exact ⟨floor_le _ _ hd, le_ceil _ _ hd⟩

theorem denom_pos {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ≤ 1) :
    0 < 1-g*t :=
  sub_pos.mpr ((mul_le_of_le_one_right hg.1.le ht).trans_lt hg.2)

theorem mono_time {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) {t u : ℝ} (htu : t ≤ u)
    (hu : u ≤ 1) : kernelP g t ≤ kernelP g u :=
  div_le_div_of_nonneg_left hg.1.le (denom_pos hg hu)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left htu hg.1.le) _)

/-- Mass increases with g since it integrates P² over the same interval. -/
theorem mono_mass {g d : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hgd : g ≤ d)
    {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ 1) (htu : t ≤ u) :
    kernelP g u - kernelP g t ≤ kernelP d u - kernelP d t := by
  have hs : uIcc t u ⊆ Icc (0:ℝ) 1 := by rw [uIcc_of_le htu]; exact Icc_subset_Icc ht hu
  rw [← kernel_primitive hg htu ht hu,← kernel_primitive hd htu ht hu]
  apply intervalIntegral.integral_mono_on htu
    (((kernel_cont hg).pow 2).mono hs).intervalIntegrable
    (((kernel_cont hd).pow 2).mono hs).intervalIntegrable
  intro x hx
  have hx1 := hx.2.trans hu
  apply pow_le_pow_left₀ (div_nonneg hg.1.le (denom_pos hg hx1).le)
  exact (div_le_div_iff₀ (denom_pos hg hx1) (denom_pos hd hx1)).mpr (by linarith only [hgd])


theorem low {g : ℕ} (hg : g < S) (hg' : (g:ℝ)/S ∈ Ioo (0:ℝ) 1) {i : ℕ}
    (hi : i ≤ last) (hlo : (tLo i : ℝ)/S ≤ t₀ (grid.x i)) :
    (pLo g (tLo i):ℝ) ≤ S * kernelP (g/S) (stop grid i) := by
  have he : stop grid i = t₀ (grid.x i) := ite_eq_left hi
  rw [← he] at hlo
  exact (p_bounds hg (show tLo i ≤ S from Nat.sub_le _ _)).1.trans
    (mul_le_mul_of_nonneg_left (mono_time hg' hlo (stop_mem grid i).2) S_pos.le)

theorem high {g : ℕ} (hg : g < S) (hg' : (g:ℝ)/S ∈ Ioo (0:ℝ) 1) {i : ℕ}
    (hi : i ≤ last) (hhi : t₀ (grid.x i) ≤ (tHi i : ℝ)/S) :
    S * kernelP (g/S) (stop grid i) ≤ (pHi g (tHi i):ℝ) := by
  have ht : tHi i ≤ S := Nat.sub_le _ _
  have ht' : (tHi i : ℝ)/S ≤ 1 := (div_le_one S_pos).mpr (by exact_mod_cast ht)
  rw [show stop grid i = t₀ (grid.x i) from ite_eq_left hi]
  exact (mul_le_mul_of_nonneg_left (mono_time hg' hhi ht') S_pos.le).trans (p_bounds hg ht).2

theorem upper_tail : S * kernelP (gHi/S) (stop grid (last+1)) ≤ (pHi gHi S:ℝ) := by
  have he : stop grid (last+1) = 1 := ite_eq_right (Nat.not_succ_le_self last)
  have hh := (p_bounds (g := gHi) (t := S) (by decide) le_rfl).2
  rw [he, ← div_self S_pos.ne']
  exact hh

theorem mass_nn (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) (i : ℕ) :
    0 ≤ mass grid i :=
  sub_nonneg.mpr (mono_time ⟨by linarith [hg.1],by linarith [hg.2]⟩
    (stop_mono grid (Nat.le_succ i)) (stop_mem _ _).2)

theorem lower_mass (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) {i : ℕ} (hi : i < last)
    (hl : (tLo (i+1) : ℝ)/S ≤ t₀ (grid.x (i+1))) (hh : t₀ (grid.x i) ≤ (tHi i : ℝ)/S) :
    (massLo i : ℝ) ≤ S * mass grid i := by
  have hm : (gLo:ℝ)/S ∈ Ioo (0:ℝ) 1 := by rw [lo_eq]; constructor <;> norm_num
  have hroot : root ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hg.1],by linarith [hg.2]⟩
  have hlo := low (by decide) hm hi hl
  have hhi := high (by decide) hm hi.le hh
  apply sub_lower _ _ (mul_nonneg S_pos.le (mass_nn hg i))
  refine (sub_le_sub hlo hhi).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (mono_mass hm hroot (lo_eq.trans_le hg.1.le)
    (stop_mem _ _).1 (stop_mem _ _).2 (stop_mono grid (Nat.le_succ i))) S_pos.le

theorem upper_mass (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) {i : ℕ} (hi : i ≤ last)
    (hl : (tLo i : ℝ)/S ≤ t₀ (grid.x i))
    (hh : i < last → t₀ (grid.x (i+1)) ≤ (tHi (i+1) : ℝ)/S) :
    S * mass grid i ≤ (massHi i : ℝ) := by
  have hm : (gHi:ℝ)/S ∈ Ioo (0:ℝ) 1 := by rw [hi_eq]; constructor <;> norm_num
  have hroot : root ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hg.1],by linarith [hg.2]⟩
  have hlo := low (by decide) hm hi hl
  have hhi : S * kernelP (gHi/S) (stop grid (i+1)) ≤
      (pHi gHi (if i < last then tHi (i+1) else S):ℝ) := by
    rcases hi.eq_or_lt with rfl | hi'
    · simpa only [lt_self_iff_false,↓reduceIte] using upper_tail
    · rw [ite_eq_left hi']; exact high (by decide) hm hi' (hh hi')
  apply le_trans _ (sub_upper _ _)
  apply le_trans _ (sub_le_sub hhi hlo)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (mono_mass hroot hm (hg.2.le.trans_eq hi_eq.symm)
    (stop_mem _ _).1 (stop_mem _ _).2 (stop_mono grid (Nat.le_succ i))) S_pos.le

end Mass

end Sharp.FO.Small
