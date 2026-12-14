module

public import ProphetSecretary.Proofs.Windows.StripEnvelope
public import ProphetSecretary.Proofs.Windows.StripPrimitive

/-! Exact midpoint samples from the previous polygon. Both the unclipped
and clipped integrals use the same local primitive. -/
@[expose] public section
open Real Set MeasureTheory
namespace Sharp.Windows.Strip.Exact

def pointAt (y : ℚ) (j : ℕ) := y*(2*j+1)/50

def gapAt (g : ℚ) (v : Vertices) (y t : ℚ) :=
  max (g*(y-t)) (primitive (clip v) y - primitive (clip v) t - (primitive v 1 - 1))

def Node.dataOK (n : Node) (g : ℚ) (v : Vertices) :=
  decide (0 < n.y ∧ n.y < 1 ∧ n.b ≤ max g ((1-primitive v n.y)/(1-n.y))) &&
  (List.range 25).all (fun j => decide (0 ≤ n.e j ∧
     n.e j ≤ gapAt g v n.y (pointAt n.y j)))

variable {m : ℕ} {a : System m} {g y t : ℚ} {v : Vertices} {n : Node}

theorem point_mem (hy : y ∈ Icc 0 1) {j : ℕ} (hj : j < 25) :
    pointAt y j ∈ Icc 0 1 := by
  have hj' : (j:ℚ) ≤ 24 := by exact_mod_cast (show j ≤ 24 by omega)
  unfold pointAt
  have hh : 0 ≤ (2:ℚ)*j+1 := by positivity
  exact ⟨div_nonneg (mul_nonneg hy.1 hh) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℚ) < 50)).mpr
      ((mul_le_mul_of_nonneg_right hy.2 hh).trans (by linarith))⟩

theorem gapAt_cast (g : ℚ) (v : Vertices) (hy : y ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    (gapAt g v y t : ℝ) = Profile.gap g y (poly v) (poly (clip v)) t := by
  have hy' : (y:ℝ) ∈ unit := ⟨by exact_mod_cast hy.1,by exact_mod_cast hy.2⟩
  have ht' : (t:ℝ) ∈ unit := ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩
  have h₁ : IntervalIntegrable (poly (clip v)) volume 0 t := ((poly_cont (clip v)).mono (Icc_subset_Icc le_rfl ht'.2)).intervalIntegrable_of_Icc ht'.1
  have h₂ : IntervalIntegrable (poly (clip v)) volume t y :=
    ((poly_cont (clip v)).mono (uIcc_subset_Icc ht' hy')).intervalIntegrable
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  unfold gapAt Profile.gap
  push_cast
  rw [primitive_eq _ hy,primitive_eq _ ht,primitive_eq _ (show (1:ℚ) ∈ Icc 0 1 by simp),
    Rat.cast_one,← he,add_sub_cancel_left]

theorem Node.data_sound (hu : Profile.Upper a (poly v) (poly (clip v))) (hg : a.g = g)
    (h : n.dataOK g v = true) :
    (n.y:ℝ) ∈ Ioo (0:ℝ) 1 ∧ (n.b:ℝ) ≤ Profile.rate a.g n.y (poly v) ∧
      n.Samples a.g (poly v) (poly (clip v)) := by
  simp only [dataOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨hy,hy',hb⟩,hs⟩ := h
  have h₁ : (n.y:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast hy,by exact_mod_cast hy'⟩
  have h₂ : n.y ∈ Icc 0 1 := ⟨hy.le,hy'.le⟩
  refine ⟨h₁,?_,h₁.1.le,hu.anti_c.mono (Icc_subset_Icc le_rfl h₁.2.le),?_,?_⟩
  · have hh := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at hh
    rw [primitive_eq v h₂] at hh
    rw [hg]
    exact hh
  · intro j hj
    exact_mod_cast (hs j hj).1
  · intro j hj
    have hh := (Rat.cast_le (K := ℝ)).mpr (hs j hj).2
    rw [gapAt_cast g v h₂ (point_mem h₂ hj),pointAt] at hh
    push_cast at hh
    rw [hg]
    exact hh

end Sharp.Windows.Strip.Exact
