module

public import ProphetSecretary.Proofs.FO.LargeGridCode
public import ProphetSecretary.Proofs.FO.LargePolygon

/-! Consequences of the rectangle parameter and polygon checks. -/

@[expose] public section
noncomputable section

namespace Sharp.FO.Large
open Big

theorem gridCheck_sound (r : Rect) (B c : ℕ) (p : Params) (m : ℕ) (N : ℕ → Node)
    (f : ℕ → Face) (h : gridCheck r B c p m N f = true) :
    ∃ v : Vertices, v.m = m ∧
      (∀ i ≤ m, v.x i = ((N i).x:ℝ)/scale) ∧ (∀ i ≤ m, v.y i = ((N i).C:ℝ)/scale) ∧
      v.x m ≤ 2048 ∧ r.d₀ < scale ∧ 2*r.d₁ ≤ B ∧ B ≤ 12*scale ∧ scale ≤ 2*c ∧ c ≤ scale ∧
      ∀ {n : ℕ} {a : Fin n → ℝ}, Speeds a → ∀ k, (∀ i, a i ≤ a k) →
        a k ≤ (r.d₁:ℝ)/scale → other a k ≤ (r.v₁:ℝ)/scale →
        ∀ s > 0, s*(1-∏ i, max (1-a i/s) 0) ≤ v.polygon.F s := by
  simp only [gridCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,hb,hb',hc,hc',h0,hy0,hl,hy,hu⟩,hp⟩,ht⟩,hk⟩ := h
  have he i hi := Bool.and_eq_true_iff.mp (GridCheck.every_sound ht i hi)
  obtain ⟨v,hm,hx,hy⟩ := GridCheck.vertices h0 hy0 hl hy
    (fun i hi => (he i hi).1)
    (fun i hi => GridCheck.every_sound hk i (Nat.lt_sub_iff_add_lt.mpr hi))
  refine ⟨v,hm,hx,hy,?_,hd,hb,hb',hc,hc',?_⟩
  · rw [hx m le_rfl,div_le_iff₀ polygon_scale_pos]
    exact_mod_cast hu
  · have hf : ∀ i < v.m, checkFace r.d₁ p (f i) (N i) (N (i+1)) = true := by
      rw [hm]; exact fun i hi => (he i hi).2
    intro n a ha k hkd hd' hv s hs
    exact major r.d₁ r.v₁ p v N f hp hf
      (by rw [hm]; exact hx) (by rw [hm]; exact hy) ha k hkd hd' hv s hs

end Sharp.FO.Large
