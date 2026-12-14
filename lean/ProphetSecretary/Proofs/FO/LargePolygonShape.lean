module

public import ProphetSecretary.Proofs.FO.LargeNode
public import ProphetSecretary.Proofs.FO.DistinguishedPolygon

/-!
Appendix A.4 of free-order.tex and large.py, lines 66–118. The integer
certificate gives an upper square-root endpoint w. Using that endpoint in
the shape itself only increases the squared mass allowed by Shape.cap.
All coordinates and values use units of 1/scale.
-/

@[expose] public section

namespace Sharp.FO.Large
open Big Set Real

structure Params where
  j : ℕ
  k : ℕ
  w : ℕ

structure Face where
  z : ℕ
  eLo : ℕ
  eHi : ℕ

def Params.dust (p : Params) (d : ℕ) := scale - (p.k*d+p.w)

def checkParams (d vmax : ℕ) (p : Params) : Bool :=
  decide (p.j*d ≤ scale ∧ scale - p.j*d ≤ d ∧ p.w ≤ d ∧ 0 < p.k ∧
    p.k*d+p.w ≤ scale ∧
    min (d^2 + vmax*scale) (p.j*d^2 + (scale - p.j*d)^2) ≤ p.k*d^2 + p.w^2)

theorem polygon_scale_pos : (0:ℝ) < scale := by norm_num [scale]

lemma scaled_cap {d v w S : ℝ} {j k : ℕ} (hS : 0 < S)
    (h : min (d^2+v*S) (j*d^2+(S-j*d)^2) ≤ k*d^2+w^2) :
    min ((d/S)^2+v/S) (j*(d/S)^2+(1-j*(d/S))^2) ≤ k*(d/S)^2+(w/S)^2 := by
  have a : (d/S)^2 + v/S = (d^2+v*S)/S^2 := by field_simp
  have b : j*(d/S)^2+(1-j*(d/S))^2 = (j*d^2+(S-j*d)^2)/S^2 := by field_simp
  have c : k*(d/S)^2+(w/S)^2 = (k*d^2+w^2)/S^2 := by field_simp
  rw [a,b,c,min_le_iff,div_le_div_iff_of_pos_right (sq_pos_of_pos hS),
    div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]
  exact min_le_iff.mp h

noncomputable def shape (d vmax : ℕ) (p : Params) (h : checkParams d vmax p = true) : Shape := by
  obtain ⟨hj,hr,hw,hk,hl,hc⟩ := of_decide_eq_true h
  have hs := polygon_scale_pos
  refine {
    D := d / (scale:ℝ)
    V := vmax / (scale:ℝ)
    w := p.w / (scale:ℝ)
    l := p.dust d / (scale:ℝ)
    j := p.j
    k := p.k
    hd := div_nonneg (Nat.cast_nonneg _) hs.le
    hw := ⟨div_nonneg (Nat.cast_nonneg _) hs.le, div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hw) hs.le⟩
    hl := div_nonneg (Nat.cast_nonneg _) hs.le
    hk := hk
    rem := ?_
    total := ?_
    cap := ?_ }
  · have he : 1 - p.j*(d/(scale:ℝ)) = ((scale-p.j*d : ℕ):ℝ)/scale := by
      rw [Nat.cast_sub hj,Nat.cast_mul]
      field_simp
    rw [he]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hs.le,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) hs.le⟩
  · rw [Params.dust,Nat.cast_sub hl,Nat.cast_add,Nat.cast_mul]
    field_simp
    ring
  · apply scaled_cap hs
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    simpa only [Nat.cast_min,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_pow] using hc'

end Sharp.FO.Large
