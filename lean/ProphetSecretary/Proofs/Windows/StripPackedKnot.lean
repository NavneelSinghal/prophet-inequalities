module

public import ProphetSecretary.Proofs.Common.PackedOrder
public import ProphetSecretary.Proofs.Windows.StripMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Interpretation of the three packed comparisons in window_price_pack.py.
R uses scale 2^50, and H and L use scale 10^9. The packed ordinates
may bound the exact mesh values on just one side. In particular, J is
rounded upward, so the H comparison is against a chord through the
rounded ordinates. It need not bound deviation from the exact H chord. -/

@[expose] public section
namespace Sharp.Windows.StripDP.Kernel.Mesh

open PackedOrder

/-- The two endpoint integers may differ from the packed ordinates there.
For example, the reciprocal test uses floors at the ends and ceilings in
the interior. The correction includes the factor m+1 for m interior nodes. -/
structure Column where
  data : ℕ
  left : ℕ
  right : ℕ
  correction : ℕ

def Column.check (s : Column) (up : Bool) (i m : ℕ) : Bool :=
  knot up s.data (i+1) m s.left s.right s.correction

noncomputable section

/-- Direction of approximation, with the first argument the true value. -/
def directed (up : Bool) (x y : ℝ) : Prop := if up then x ≤ y else y ≤ x

/-- The endpoint line must absorb the shift. Both shift and endpoints
are expressed here in the integer table's units. -/
def absorbs (up : Bool) (u e v : ℝ) : Prop :=
  if up then u + e ≤ v else v + e ≤ u

structure Column.Fits (s : Column) (up : Bool) (i m : ℕ)
    (f : ℕ → ℝ) (p : Ends) (D e : ℝ) : Prop where
  pos : 0 < D
  leftSize : s.left ≤ 2^52
  rightSize : s.right ≤ 2^52
  correctionSize : s.correction ≤ 2^64
  size : ∀ t < m, digit s.data 72 (i+1+t) ≤ 2^52
  ordinates : ∀ t < m, directed up (D*f (i+1+t)) (digit s.data 72 (i+1+t))
  first : directed up (f i) p.first
  last : directed up (f (i+(m+1))) p.last
  shift : (s.correction : ℝ) ≤ ((m:ℝ)+1)*e
  left : absorbs up s.left e (D*p.first)
  right : absorbs up s.right e (D*p.last)

variable {i m : ℕ} {a : Test} {R H L : Ends}

/-- Convert a dyadic error to the integer correction for a column of
scale d. The reciprocal column takes d = 2^50. For H and L take d = 10^9. -/
theorem correction_floor {e d : ℕ} (hm : m < 256) (he : e ≤ 2^56) (hd : d ≤ 2^50) :
    e*(m+1)*d/2^50 ≤ 2^64 ∧
    (↑(e*(m+1)*d/2^50 : ℕ) : ℝ) ≤ ((m:ℝ)+1)*(e*(d:ℝ)/2^50) := by
  have h := Nat.div_mul_le_self (e*(m+1)*d) (2^50)
  constructor
  · have hb : e*(m+1)*d ≤ (2^56)*256*(2^50) :=
      Nat.mul_le_mul (Nat.mul_le_mul he hm) hd
    omega
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  convert h' using 1 <;> ring_nf

theorem correction_reciprocal {e : ℕ} (hm : m < 256) (he : e ≤ 2^56) :
    (m+1)*e ≤ 2^64 ∧ (↑((m+1)*e : ℕ) : ℝ) ≤ ((m:ℝ)+1)*e := by
  have hb : (m+1)*e ≤ 256 * 2^56 := Nat.mul_le_mul hm he
  exact ⟨by omega, by push_cast; exact le_rfl⟩

/-- The interior reciprocal only needs an upper bound. This is the
product test performed at each index before checking the strips. -/
theorem reciprocal_ordinate {v r : ℕ} {x : ℝ} (hv : 0 < v)
    (hx : x = (v:ℝ)/10^9) (hr : 2^50 * 10^9 ≤ r*v) :
    (2:ℝ)^50 * (1/x) ≤ r := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr hr
  push_cast at hc
  rw [hx, ← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  convert hc using 1
  ring

private theorem interp (i m t : ℕ) (D : ℝ) (p : Ends) :
    (((m:ℝ)+1)*D) * p.eval (coord i (i+(m+1)) (i+1+t)) =
      ((m:ℝ)-t)*(D*p.first) + ((t:ℝ)+1)*(D*p.last) := by
  have hn : (0:ℝ) < m+1 := by positivity
  unfold Ends.eval coord line
  push_cast
  rw [show (i:ℝ) + (m+1) - i = m+1 by ring]
  field_simp
  ring

theorem Column.sound {s : Column} {up : Bool} {f : ℕ → ℝ} {p : Ends} {D e : ℝ}
    (hm : m < 256) (hf : s.Fits up i m f p D e) (h : s.check up i m = true) :
    ∀ k, i ≤ k → k ≤ i+(m+1) → directed up (f k) (p.eval (coord i (i+(m+1)) k)) := by
  intro k hk hk'
  rcases hk.eq_or_lt with rfl|hk
  · simpa [Ends.eval,coord,line] using hf.first
  rcases hk'.eq_or_lt with rfl|hk'
  · have hn : (0:ℝ) < (↑(i+(m+1) : ℕ):ℝ)-i :=
      sub_pos.mpr (by exact_mod_cast hk)
    rw [coord, div_self hn.ne']
    simpa [Ends.eval,line] using hf.last
  let t := k-(i+1)
  have ht : t < m := by omega
  have he : k = i+1+t := by omega
  rw [he]
  have hc := knot_sound hm hf.leftSize hf.rightSize hf.correctionSize
    hf.size h t ht
  have hd := hf.ordinates t ht
  have hl := hf.left
  have hr := hf.right
  have hn : (0:ℝ) < m+1 := by positivity
  have hy : (0:ℝ) ≤ (m:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast ht.le)
  have hx : (0:ℝ) ≤ (t:ℝ)+1 := by positivity
  have hp := mul_pos hn hf.pos
  have hi := interp i m t D p
  have hs := hf.shift
  cases up <;> simp only [directed, absorbs, Bool.false_eq_true, ite_false, ite_true]
    at hc hd hl hr ⊢
  all_goals
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast [Nat.cast_sub ht.le] at hc'
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc', hs, hi, mul_le_mul_of_nonneg_left hd hn.le,
      mul_le_mul_of_nonneg_left hl hy, mul_le_mul_of_nonneg_left hr hx]

/-- Supply the node inequalities required by Mesh.reciprocal, Mesh.height
and Mesh.lower from the three packed comparisons. The errors er, eh, el
are in units of 2^-50. -/
theorem of_packed {r h l : Column} {er eh el : ℕ}
    (hm : m < 256) (hdec : L.last ≤ L.first)
    (hr : r.Fits true i m (fun k => 1/a.p.L (a.t k)) R (2^50) er)
    (hh : h.Fits true i m (fun k => a.p.H (a.t k)) H (10^9) (eh*10^9/2^50))
    (hl : l.Fits false i m (fun k => a.p.L (a.t k)) L (10^9) (el*10^9/2^50))
    (hc : (r.check true i m && h.check true i m && l.check false i m) = true) :
    Bounds a i (i+(m+1)) R H L := by
  simp only [Bool.and_eq_true] at hc
  exact ⟨hdec, Column.sound hm hr hc.1.1, Column.sound hm hh hc.1.2,
    Column.sound hm hl hc.2⟩

end
end Sharp.Windows.StripDP.Kernel.Mesh
