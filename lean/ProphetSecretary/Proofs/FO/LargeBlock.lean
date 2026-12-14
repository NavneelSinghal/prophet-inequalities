module

public import ProphetSecretary.Proofs.FO.LargeNode
public import ProphetSecretary.Proofs.FO.LargeLogDefs
public import ProphetSecretary.Proofs.FO.DistinguishedPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.FO.Large

/-! free-order.tex, Arithmetic for the partition bound. The threshold
and the height are rounded from exact rational numbers in large.py.
Natural subtraction clips the threshold from below at zero. -/

def cutNat (c x P : ℕ) := min A (scale - ((P*scale+(c*x-1))/(c*x)))

def cap (B c X : ℕ) :=
  (scale+B)*X*(loss (A*scale/X)+40010) - B*c*A

structure BlockData (g : Polygon) (p : LocalScore) (N : ℕ → Node) (B c : ℕ) : Prop where
  ha : p.a = 0.74544034
  hB : p.B = B/(scale:ℝ)
  hBmax : p.B ≤ 12
  hc : p.cost = c/(scale:ℝ)
  hX : g.x g.m ≤ 2048
  hx : ∀ i ≤ g.m, g.x i = (N i).x/(scale:ℝ)
  hC : ∀ i ≤ g.m, g.F (g.x i) = (N i).C/(scale:ℝ)
  hP : ∀ i ≤ g.m, (N i).P/(scale:ℝ)^2 = Big.nodeP p (g.x i)
  hb : ∀ i ≤ g.m, 0 < g.x i → (N i).b = ⌊Big.cut p (g.x i)*scale⌋₊
  hhb : ∀ i ≤ g.m, (N i).hb = loss (N i).b

theorem block_scale_pos : (0:ℝ) < scale := by norm_num [scale]
theorem block_A : (A:ℝ) = 0.74544034*scale := by norm_num [A,scale]

theorem block_floor (m n : ℕ) (hn : 0 < n) :
    m/n = ⌊(m:ℝ)/n⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self m n
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ m hn

private theorem floor_diff (m n s : ℕ) (hn : 0 < n) :
    s - (m+(n-1))/n = ⌊max 0 ((s:ℝ)-m/n)⌋₊ := by
  apply eq_of_forall_le_iff
  intro k
  rcases k.eq_zero_or_pos with h | h
  · simp [h]
  have hk : (0:ℝ) < k := by positivity
  rw [Nat.le_floor_iff (le_max_left _ _),le_max_iff, or_iff_right hk.not_ge,
    le_sub_comm,div_le_iff₀ (by positivity),sub_mul,le_sub_iff_add_le]
  have he : (m+(n-1))/n+k ≤ s ↔ m+k*n ≤ s*n := by
    by_cases hks : k ≤ s
    · rw [← Nat.le_sub_iff_add_le hks,Nat.div_le_iff_le_mul hn,Nat.sub_mul]
      have hkn := Nat.mul_le_mul_right n hks
      omega
    · have hkn := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hks) hn
      have hq := Nat.zero_le ((m+(n-1))/n)
      omega
  rw [show k ≤ s - (m+(n-1))/n ↔ (m+(n-1))/n+k ≤ s by omega,he]
  norm_cast

theorem cutNat_eq {p : LocalScore} {c x P : ℕ} {X : ℝ} (ha : p.a = 0.74544034)
    (hc : p.cost = c/(scale:ℝ)) (hx : X = x/(scale:ℝ))
    (hP : P/(scale:ℝ)^2 = Big.nodeP p X) (hX : 0 < X) :
    cutNat c x P = ⌊Big.cut p X*scale⌋₊ := by
  have hs := block_scale_pos
  have hp : 0 < c*x := by
    have hc' := p.hc.1
    rw [hc] at hc'
    rw [hx] at hX
    exact Nat.mul_pos (by exact_mod_cast (div_pos_iff_of_pos_right hs).mp hc')
      (by exact_mod_cast (div_pos_iff_of_pos_right hs).mp hX)
  have he : (1-Big.nodeP p X/(p.cost*X))*scale = (scale:ℝ)-(↑(P*scale:ℕ):ℝ)/(c*x:ℕ) := by
    rw [← hP,hc,hx]
    push_cast
    field_simp

  rw [Big.cut,max_mul_of_nonneg _ _ hs.le,zero_mul,min_mul_of_nonneg _ _ hs.le,he,
    ha,← block_A,max_min_distrib_left,max_eq_right (Nat.cast_nonneg A),
    cutNat, floor_diff _ _ _ hp]
  exact ((Nat.floor_mono (R := ℝ)).map_min.trans
    (congrArg (fun z => min z _) (Nat.floor_natCast A))).symm

namespace BlockData
variable {g : Polygon} {p : LocalScore} {N : ℕ → Node} {B c i j : ℕ}
    (d : BlockData g p N B c)
include d

theorem x_lt (hj : j ≤ g.m) (hij : i < j) : (N i).x < (N j).x := by
  have h := g.nod_lt hj hij
  rw [d.hx i (hij.le.trans hj),d.hx j hj,div_lt_div_iff_of_pos_right block_scale_pos] at h
  exact_mod_cast h

theorem C_le (hj : j ≤ g.m) (hij : i ≤ j) : (N i).C ≤ (N j).C := by
  have hi := hij.trans hj
  have h := g.F_mono (g.nod_nonneg hi) (g.nod_nonneg hj) (g.nod_le hj hij)
  rw [d.hC i hi,d.hC j hj,div_le_div_iff_of_pos_right block_scale_pos] at h
  exact_mod_cast h

theorem input_eq (hj : j ≤ g.m) (hij : i < j) :
    input (N i) (N j) = ⌊p.a*g.ht i j*scale⌋₊ := by
  have hi := hij.le.trans hj
  have hx := d.x_lt hj hij
  rw [input,block_floor _ _ (Nat.sub_pos_of_lt hx)]
  congr 1
  rw [Polygon.ht,Polygon.width,d.hC j hj,d.hC i hi,d.hx j hj,d.hx i hi,
    Nat.cast_mul,Nat.cast_sub (d.C_le hj hij.le),Nat.cast_sub hx.le,
    ← sub_div,← sub_div,div_div_div_cancel_right₀ block_scale_pos.ne',d.ha,block_A]
  ring

end BlockData
end Sharp.FO.Large
