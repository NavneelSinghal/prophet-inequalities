module

public import ProphetSecretary.Proofs.FO.LargePolygonCode
public import ProphetSecretary.Proofs.FO.LargeExp

/-! Appendix A.4. The checked integer data imply the prefix bound required
by the majorization field of Big.Box.Valid. -/

@[expose] public section
noncomputable section

namespace Sharp.FO.Large
open Big

theorem major (d vmax : ℕ) (p : Params) (v : Vertices) (N : ℕ → Node) (f : ℕ → Face)
    (hp : checkParams d vmax p = true)
    (hc : ∀ i < v.m, checkFace d p (f i) (N i) (N (i+1)) = true)
    (hx : ∀ i ≤ v.m, v.x i = ((N i).x : ℝ)/scale)
    (hy : ∀ i ≤ v.m, v.y i = ((N i).C : ℝ)/scale)
    {n : ℕ} {a : Fin n → ℝ} (ha : Speeds a) (k : Fin n) (hk : ∀ i, a i ≤ a k)
    (hd : a k ≤ (d:ℝ)/scale) (hv : other a k ≤ (vmax:ℝ)/scale) (s : ℝ) (hs : 0 < s) :
    s*(1-∏ i, max (1-a i/s) 0) ≤ v.polygon.F s :=
  (shape d vmax p hp).polygon_major v
    (faces_of_checks expCheck_sound d vmax p v N f hp hc hx hy) ha k hk hd hv s hs

end Sharp.FO.Large
