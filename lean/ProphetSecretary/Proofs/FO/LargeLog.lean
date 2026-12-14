module

public import ProphetSecretary.Proofs.FO.LargeLogTable
public import ProphetSecretary.Proofs.FO.LargeLogError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Large

/-- free-order.tex:2211–2223. Split u into its grid point u₀ and
a remainder w with 1-u = (1-u₀)(1-w). The paper uses 40000 units
throughout, although the calculation below needs just 2434. -/
theorem loss_bounds {x : ℕ} (hx : x ≤ 940 * step) :
    -(scale:ℝ) * Real.log (1 - (x:ℝ)/scale) ∈ Icc (loss x : ℝ) ((loss x:ℝ)+40000) := by
  let i := x/step
  let a := i*step
  let r := x%step
  let v := r*scale/(scale-a)
  let w := (r:ℝ)/((scale:ℝ)-a)
  have st : 0 < step := by decide
  have ha : a ≤ x := Nat.div_mul_le_self x step
  have hi : i ≤ 940 :=
    (Nat.le_of_mul_le_mul_right (ha.trans hx) st)
  have hx' : a+r = x := by
    unfold a i r
    rw [mul_comm, Nat.div_add_mod]
  have hx'' : (a:ℝ)+r = x := by exact_mod_cast hx'
  have hr : r < step := Nat.mod_lt _ st
  have ha' : a < scale := lt_of_le_of_lt (ha.trans hx) (by decide)
  have hd : 0 < (scale:ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr ha')
  have sp : 0 < (scale:ℝ) := Quad.spos
  have hgrid : (a:ℝ)/scale ≤ 0.94 := by
    rw [div_le_iff₀ sp]
    exact (Nat.cast_le.mpr (ha.trans hx)).trans (by norm_num [step,scale])
  have hw : w ≤ 1/60 := by
    unfold w
    rw [div_le_div_iff₀ hd (by norm_num)]
    have hr' : (r:ℝ) < step := Nat.cast_lt.mpr hr
    have ha'' : (a:ℝ) ≤ (↑(940*step:ℕ):ℝ) := Nat.cast_le.mpr (ha.trans hx)
    push_cast at ha''
    linarith [show (1000:ℝ)*step = scale by norm_num [step,scale]]
  have hv : (scale:ℝ)*w ∈ Icc (v:ℝ) ((v:ℝ)+1) := by
    have ht := Quad.floor_bounds (r*scale) (Nat.sub_pos_of_lt ha')
    rw [Nat.cast_mul, Nat.cast_sub ha'.le, mul_comm (r:ℝ) (scale:ℝ), mul_div_assoc] at ht
    exact ht
  have hv' : (v:ℝ)/scale ≤ w :=
    (div_le_iff₀ sp).mpr (by rw [mul_comm]; exact hv.1)
  have hw' : w < 1 := by linarith
  have hwerr := round_error (c:=2) hw' hv' (by
    rw [mul_sub, mul_div_cancel₀ _ sp.ne']; linarith [hv.2]) (by linarith)
  have hs := series_error (x:=v) rfl (hv'.trans hw) (by norm_num) small_tail
  have hl := series_error (x:=a) rfl hgrid (by norm_num) table_tail
  have he : 1 - (x:ℝ)/scale = (1-(a:ℝ)/scale)*(1-w) := by
    rw [← hx'', show 1 - (a:ℝ)/scale = ((scale:ℝ)-a)/scale by rw [sub_div,div_self sp.ne']]
    unfold w
    field_simp
    ring
  rw [he, Real.log_mul (by linarith) (by linarith),loss]
  change _ ∈ Icc (((lookup i + small v:ℕ)):ℝ) ((((lookup i + small v:ℕ)):ℝ)+40000)
  rw [Nat.cast_add, small_eq, lookup_eq hi]
  unfold a at hl
  constructor <;> linarith only [hs.1, hs.2, hl.1, hl.2, hwerr.1, hwerr.2]

theorem loss_rounded {u : ℝ} (hu : u ∈ Icc (0:ℝ) 0.74544034)
    {x : ℕ} (hx : u * scale ∈ Icc (x:ℝ) (x+1:ℝ)) :
    -(scale:ℝ) * Real.log (1-u) ∈ Icc (loss x : ℝ) ((loss x:ℝ)+40010) := by
  have sp : 0 < (scale:ℝ) := Quad.spos
  have h : x ≤ 940*step := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (hx.1.trans (mul_le_mul_of_nonneg_right hu.2 sp.le)).trans
      (by norm_num [step,scale])
  have h1 := loss_bounds h
  have h2 := round_error (c:=10) (show u < 1 by linarith [hu.2])
    ((div_le_iff₀ sp).mpr hx.1) (by
      rw [mul_sub,mul_div_cancel₀ _ sp.ne']; linarith [hx.2]) (by linarith [hu.2])
  exact ⟨h1.1.trans h2.1, by linarith [h1.2,h2.2]⟩

theorem loss_floor {u : ℝ} (hu : u ∈ Icc (0:ℝ) 0.74544034) :
    -(scale:ℝ) * Real.log (1-u) ∈
      Icc (loss ⌊u * scale⌋₊ : ℝ) ((loss ⌊u * scale⌋₊ : ℝ)+40010) :=
  loss_rounded hu ⟨Nat.floor_le (mul_nonneg hu.1 (Nat.cast_nonneg _)),
    (Nat.lt_floor_add_one _).le⟩

end Sharp.FO.Large
