module

public import ProphetSecretary.Proofs.Windows.StripKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A bracket may contain several grid intervals. It suffices to check
the shifted chords at the grid nodes. H and L interpolate exactly
within a cell, and the reciprocal of positive affine L is convex. -/
@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.StripDP.Kernel

structure Mesh (a : Test) : Prop where
  L : ∀ i < a.m, ∀ z ∈ Icc (0:ℝ) 1,
    a.p.L (line z (a.t i) (a.t (i+1))) = line z (a.p.L (a.t i)) (a.p.L (a.t (i+1)))
  H : ∀ i < a.m, ∀ z ∈ Icc (0:ℝ) 1,
    a.p.H (line z (a.t i) (a.t (i+1))) = line z (a.p.H (a.t i)) (a.p.H (a.t (i+1)))

namespace Mesh
variable {a : Test} {i j k : ℕ} {R H L : Ends} {z : ℝ}

def coord (i j k : ℕ) := ((k:ℝ)-i)/((j:ℝ)-i)

structure Bounds (a : Test) (i j : ℕ) (R H L : Ends) : Prop where
  decreasing : L.last ≤ L.first
  r : ∀ k, i ≤ k → k ≤ j → 1/a.p.L (a.t k) ≤ R.eval (coord i j k)
  h : ∀ k, i ≤ k → k ≤ j → a.p.H (a.t k) ≤ H.eval (coord i j k)
  l : ∀ k, i ≤ k → k ≤ j → L.eval (coord i j k) ≤ a.p.L (a.t k)

private theorem locate (hij : i < j) {v : ℝ} (hv : v ∈ Icc (i:ℝ) j) :
    ∃ k : ℕ, i ≤ k ∧ k < j ∧ v ∈ Icc (k:ℝ) (k+1) := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨i,le_rfl,lt_add_one _,by simpa using hv⟩
  | succ j _ ih =>
    rcases le_total v (j:ℝ) with h|h
    · obtain ⟨k,hk,hk',hu⟩ := ih ⟨hv.1,h⟩
      exact ⟨k,hk,Nat.lt_succ_of_lt hk',hu⟩
    exact ⟨j,by omega,lt_add_one _,h,by simpa using hv.2⟩

private theorem cell (a : Test) (hij : i < j) (hz : z ∈ Icc (0:ℝ) 1) :
    ∃ k, i ≤ k ∧ k < j ∧ ∃ t ∈ Icc (0:ℝ) 1,
      line z (a.t i) (a.t j) = line t (a.t k) (a.t (k+1)) ∧
      ∀ p : Ends, p.eval z = line t (p.eval (coord i j k)) (p.eval (coord i j (k+1))) := by
  have hd : (i:ℝ) < j := by exact_mod_cast hij
  let v := line z (i:ℝ) j
  have hv : v ∈ Icc (i:ℝ) j := by
    unfold v line
    constructor <;> linarith only [mul_nonneg hz.1 (sub_nonneg.mpr hd.le),
      mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hd.le)]
  obtain ⟨k,hk,hkj,hs⟩ := locate hij hv
  refine ⟨k,hk,hkj,v-k,⟨sub_nonneg.mpr hs.1,by linarith only [hs.2]⟩,?_,?_⟩
  · unfold Test.t v line
    push_cast
    ring
  intro p
  unfold Ends.eval coord v line
  push_cast
  have := sub_pos.mpr hd
  field_simp
  ring

private theorem node_mem (hm : 0 < a.m) (hk : k ≤ a.m) : a.t k ∈ unit := by
  have h : 0 < (a.m:ℝ) := by exact_mod_cast hm
  exact ⟨div_nonneg (Nat.cast_nonneg _) h.le,(div_le_one h).mpr (by exact_mod_cast hk)⟩

private theorem inverse_line {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : z ∈ Icc (0:ℝ) 1) : 1/line z x y ≤ line z (1/x) (1/y) := by
  have hp : 0 < line z x y := by
    rcases hz.1.eq_or_lt with he|he
    · simpa [line,← he] using hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz.2) hx.le) (mul_pos he hy)
  rw [div_le_iff₀ hp]
  unfold line
  field_simp
  linarith only [mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg (x-y))]

theorem reciprocal (ha : Setup a) (hm : Mesh a) (hij : i < j) (hj : j ≤ a.m)
    (hb : Bounds a i j R H L) :
    ∀ z ∈ Icc (0:ℝ) 1, 1/a.p.L (line z (a.t i) (a.t j)) ≤ R.eval z := by
  intro z hz
  obtain ⟨k,hk,hkj,t,ht,hy,hw⟩ := cell a hij hz
  have hkm := hkj.trans_le hj
  rw [hy,hm.L k hkm t ht,hw R]
  refine (inverse_line (ha.hl _ (node_mem (by omega) hkm.le))
    (ha.hl _ (t_unit hkm)) ht).trans ?_
  exact line_le ht (hb.r k hk hkj.le) (hb.r _ (Nat.le_succ_of_le hk) hkj)

theorem height (_ha : Setup a) (hm : Mesh a) (hij : i < j) (hj : j ≤ a.m)
    (hb : Bounds a i j R H L) :
    ∀ z ∈ Icc (0:ℝ) 1, a.p.H (line z (a.t i) (a.t j)) ≤ H.eval z := by
  intro z hz
  obtain ⟨k,hk,hkj,t,ht,hy,hw⟩ := cell a hij hz
  rw [hy,hm.H k (hkj.trans_le hj) t ht,hw H]
  exact line_le ht (hb.h k hk hkj.le) (hb.h _ (Nat.le_succ_of_le hk) hkj)

theorem lower (ha : Setup a) (hm : Mesh a) (hij : i < j) (hj : j ≤ a.m)
    (hb : Bounds a i j R H L) : Lower a (a.t i) (a.t j) L := by
  refine ⟨hb.decreasing,?_,?_⟩
  · intro Y hY
    have hi := node_mem (a:=a) (k:=i) (by omega) (hij.le.trans hj)
    have hl : L.first ≤ a.p.L (a.t i) := by
      simpa [Ends.eval,coord,line] using hb.l i le_rfl hij.le
    exact hl.trans (ha.hp.2.2.1 ⟨hY.1,hY.2.trans hi.2⟩ hi hY.2)
  intro z hz
  obtain ⟨k,hk,hkj,t,ht,hy,hw⟩ := cell a hij hz
  rw [hy,hm.L k (hkj.trans_le hj) t ht,hw L]
  exact line_le ht (hb.l k hk hkj.le) (hb.l _ (Nat.le_succ_of_le hk) hkj)

end Mesh
end Sharp.Windows.StripDP.Kernel
