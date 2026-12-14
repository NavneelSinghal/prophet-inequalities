module

public import ProphetSecretary.Proofs.FO.LargePolygonShape

/-!
For each interior cell, check the two endpoints against its supporting
line. Instead of storing a separately rounded slope and intercept, we clear
the common positive denominator and check the integer inequality directly.
-/

@[expose] public section
namespace Sharp.FO.Large
open Set Real Big

/-- After multiplying the ordinate by the positive denominator, the
upper line is offset + (den - decay) * x in integer grid coordinates. -/
structure UpperLine where
  offset : ℕ
  decay : ℕ
  den : ℕ

def upperLine (d : ℕ) (p : Params) (f : Face) : UpperLine :=
  let z := f.z
  let r := (z-d)^(p.k-1)
  let P := r*(z-d)*(z-p.w)
  let N := r*(p.dust d*(z-d)*(z-p.w)+p.k*d*z*(z-p.w)+p.w*z*(z-d))
  let Z := z^(p.k-1)*z*z
  ⟨N*f.eHi*z, (P*z + N)*f.eLo, scale*Z*z⟩

def UpperLine.check (L : UpperLine) (a : Node) : Bool :=
  decide (L.offset + L.den*a.x ≤ L.den*a.C + L.decay*a.x)

/-- Scaled versions of the product and intercept in Appendix A.4. -/
private lemma tangent_formula {d w l z S : ℝ} (k : ℕ) (hz : 0 < z) (hs : 0 < S) :
    let r := (z-d)^(k-1)
    let P := r*(z-d)*(z-w)
    let N := r*(l*(z-d)*(z-w)+k*d*z*(z-w)+w*z*(z-d))
    let Z := z^(k-1)*z*z
    prodAt (d/S) (w/S) (l/S) k (z/S) = P/Z*exp (-l/z) ∧
    nu (d/S) (w/S) (l/S) k (z/S) = N/(Z*S)*exp (-l/z) := by
  have hd : 1 - d/S/(z/S) = (z-d)/z := by field_simp
  have hw : 1 - w/S/(z/S) = (z-w)/z := by field_simp
  have hl : -(l/S)/(z/S) = -l/z := by field_simp
  dsimp only [nu,prodAt,prod0]
  simp only [hd,hw,hl,div_pow]
  constructor <;> field_simp

private lemma tangent_bound {P N Z S x y Elo Ehi E z : ℝ}
    (hp : 0 ≤ P) (hn : 0 ≤ N) (hx : 0 ≤ x)
    (hZ : 0 < Z) (hs : 0 < S) (hz : 0 < z)
    (hl : Elo/S ≤ E) (hu : E ≤ Ehi/S)
    (h : N*Ehi*z + S*Z*z*x ≤ S*Z*z*y + (P*z+N)*Elo*x) :
    N/(Z*S)*E + (1 - P/Z*E - N/(Z*S)*E/(z/S))*(x/S) ≤ y/S := by
  have h1 := mul_le_mul_of_nonneg_right (le_div_iff₀ hs |>.mp hu) (mul_nonneg hn hz.le)
  have h2 := mul_le_mul_of_nonneg_right (div_le_iff₀ hs |>.mp hl)
    (mul_nonneg (add_nonneg (mul_nonneg hp hz.le) hn) hx)
  apply (mul_le_mul_iff_right₀ (show 0 < S*S*Z*z from by positivity)).mp
  calc
    _ = N*(E*S)*z + S*Z*z*x - (P*z+N)*(E*S)*x := by field_simp; ring
    _ ≤ S*Z*z*y := by linarith only [h1,h2,h]
    _ = _ := by field_simp

private lemma tangent_real {d w l z S Elo Ehi x y : ℝ} (k : ℕ)
    (hs : 0 < S) (hz : 0 < z) (hd : 0 ≤ d) (hdz : d ≤ z)
    (hw : 0 ≤ w) (hwz : w ≤ z) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (he : Elo/S ≤ exp (-l/z) ∧ exp (-l/z) ≤ Ehi/S)
    (h : let r := (z-d)^(k-1)
         let P := r*(z-d)*(z-w)
         let N := r*(l*(z-d)*(z-w)+k*d*z*(z-w)+w*z*(z-d))
         let Z := z^(k-1)*z*z
         N*Ehi*z + S*Z*z*x ≤ S*Z*z*y + (P*z+N)*Elo*x) :
    nu (d/S) (w/S) (l/S) k (z/S) + sigma (d/S) (w/S) (l/S) k (z/S)*(x/S) ≤ y/S := by
  obtain ⟨hp,hn⟩ := tangent_formula (d:=d) (w:=w) (l:=l) k hz hs
  rw [sigma,hp,hn]
  have hzd := sub_nonneg.mpr hdz
  have hzw := sub_nonneg.mpr hwz
  apply tangent_bound _ _ hx _ hs hz he.1 he.2 h <;> positivity

theorem upperLine_sound {d vmax : ℕ} {p : Params} {f : Face} {a : Node}
    (hp : checkParams d vmax p = true) (hz : d < f.z)
    (he : (f.eLo:ℝ)/scale ≤ exp (-(p.dust d:ℝ)/f.z) ∧
      exp (-(p.dust d:ℝ)/f.z) ≤ (f.eHi:ℝ)/scale)
    (h : (upperLine d p f).check a = true) :
    let c := shape d vmax p hp
    nu c.D c.w c.l c.k ((f.z:ℝ)/scale) +
      sigma c.D c.w c.l c.k ((f.z:ℝ)/scale)*((a.x:ℝ)/scale) ≤ (a.C:ℝ)/scale := by
  have hw := (of_decide_eq_true hp).2.2.1
  have hwz := hw.trans hz.le
  apply tangent_real p.k polygon_scale_pos
    (Nat.cast_pos.mpr (Nat.zero_le d |>.trans_lt hz)) (Nat.cast_nonneg d) (Nat.cast_le.mpr hz.le)
    (Nat.cast_nonneg p.w) (Nat.cast_le.mpr hwz) (Nat.cast_nonneg (p.dust d))
    (Nat.cast_nonneg a.x) he
  have hh := Nat.cast_le (α := ℝ) |>.mpr (of_decide_eq_true h)
  simpa only [upperLine, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hz.le,
    Nat.cast_sub hwz, Nat.cast_pow] using hh

end Sharp.FO.Large
