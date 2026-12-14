module

public import ProphetSecretary.Proofs.FO.LargePolygonTangent
public import ProphetSecretary.Proofs.FO.LargeExpCode

/-! Face checker for the polygon in Appendix A.4. No intersection
coordinates have to be recomputed. It suffices to check a common
supporting line at the two endpoints of each segment. -/

@[expose] public section
namespace Sharp.FO.Large
open Set Real Big

/-- The two dust endpoints in large.py differ by at most one scale unit.
The lower Taylor estimate at the larger endpoint is also valid at the
smaller one. Rounding the intermediate terms can make it more accurate. -/
def expBracket (l z u v : ℕ) : Bool :=
  expCheck l z u v || (expCheck l z 0 v && expCheck (l+1) z u scale)

theorem expBracket_sound
    (exp_sound : ∀ l z u v, expCheck l z u v = true →
      (u:ℝ)/scale ≤ exp (-(l:ℝ)/z) ∧ exp (-(l:ℝ)/z) ≤ (v:ℝ)/scale)
    {l z u v : ℕ} (h : expBracket l z u v = true) :
    (u:ℝ)/scale ≤ exp (-(l:ℝ)/z) ∧ exp (-(l:ℝ)/z) ≤ (v:ℝ)/scale := by
  rw [expBracket,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with direct | ⟨hi,lo⟩
  · exact exp_sound _ _ _ _ direct
  · refine ⟨(exp_sound _ _ _ _ lo).1.trans (Real.exp_le_exp.mpr ?_), (exp_sound _ _ _ _ hi).2⟩
    exact div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (Nat.le_succ l))) (Nat.cast_nonneg z)

def checkFace (d : ℕ) (p : Params) (f : Face) (a b : Node) : Bool :=
  decide (a.x ≤ a.C ∧ b.x ≤ b.C) || decide (scale ≤ a.C ∧ scale ≤ b.C) ||
    (decide (d < f.z) && expBracket (p.dust d) f.z f.eLo f.eHi &&
      (upperLine d p f).check a && (upperLine d p f).check b)

theorem faces_of_checks
    (exp_sound : ∀ l z u v, expCheck l z u v = true →
      (u:ℝ)/scale ≤ exp (-(l:ℝ)/z) ∧ exp (-(l:ℝ)/z) ≤ (v:ℝ)/scale)
    (d vmax : ℕ) (p : Params) (v : Vertices) (N : ℕ → Node) (f : ℕ → Face)
    (hp : checkParams d vmax p = true)
    (hc : ∀ i < v.m, checkFace d p (f i) (N i) (N (i+1)) = true)
    (hx : ∀ i ≤ v.m, v.x i = ((N i).x : ℝ)/scale)
    (hy : ∀ i ≤ v.m, v.y i = ((N i).C : ℝ)/scale) :
    (shape d vmax p hp).Faces v := by
  intro i hi
  have hh := hc i hi
  simp only [checkFace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hs := polygon_scale_pos
  rcases hh with (⟨ha,hb⟩|⟨ha,hb⟩)|⟨⟨⟨hz,he⟩,ha⟩,hb⟩
  · left
    rw [hx _ hi.le,hx _ hi,hy _ hi.le,hy _ hi]
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) hs.le,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hs.le⟩
  · right; left
    rw [hy _ hi.le,hy _ hi]
    exact ⟨(one_le_div hs).mpr (Nat.cast_le.mpr ha), (one_le_div hs).mpr (Nat.cast_le.mpr hb)⟩
  · right; right
    have hexp := expBracket_sound exp_sound he
    refine ⟨(f i).z / (scale:ℝ), (div_lt_div_iff_of_pos_right hs).mpr (Nat.cast_lt.mpr hz), ?_⟩
    intro j hj
    rcases (show j = i ∨ j = i+1 by simpa using hj) with rfl | rfl
    · rw [hx _ hi.le,hy _ hi.le]
      exact upperLine_sound hp hz hexp ha
    · rw [hx _ hi,hy _ hi]
      exact upperLine_sound hp hz hexp hb

end Sharp.FO.Large
