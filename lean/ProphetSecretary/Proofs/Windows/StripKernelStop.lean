module

public import ProphetSecretary.Proofs.Windows.StripKernelEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The zeroth coefficient is unaffected by truncation. All coefficients
are nonnegative, so its lower bound excludes the right anchor for every
probability in a strip, unless that anchor is already the unit endpoint. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set Single Kernel PackedMoment PackedMoment.Lanes
open Sharp.Windows.Strip
open Polynomial Finset PackedOrder
set_option exponentiation.threshold 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {z : Poly.Strip} {u : ℝ} {s : Receipt} {p : Input} {row : Row}

def Strip.stopOK (z : Poly.Strip) (m : ℕ) :=
  Nat.beq z.right 4000 ||
    Nat.ble (Nat.add (Nat.mul z.e (10^81/4000)) 1) (digit (raw z.l z.r m) 320 0)

private theorem constant_le (f : ℕ[X]) (h : 0 ≤ u) :
    (f.coeff 0:ℝ) ≤ Truncate.value u f := by
  change _ ≤ f.eval₂ (Nat.castRingHom ℝ) u
  rw [eval₂_eq_sum_range]
  have H := Finset.single_le_sum (f:=fun i => (f.coeff i:ℝ)*u^i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h i))
    (show 0 ∈ range (f.natDegree+1) by simp)
  simpa using H

private theorem rescale {e n : ℕ} (h : (e:ℝ) * ((↑(10^81/4000 : ℕ)):ℝ) < (n:ℝ)) :
    (e:ℝ)/4000 < (n:ℝ)/10^81 := by
  norm_num at h ⊢
  linarith only [h]

theorem Strip.stop (hl : Lanes.Valid z.l z.r) (hu : u ∈ Icc (0:ℝ) 1)
    (h : Ready p row s) (hi : z.right ≤ 4000) (hm : z.b u * s.P z.right ≤ 6400000000000)
    (hc : z.stopOK (s.q z.right) = true) :
    1 ≤ (p.full row).t z.right ∨ z.finish < theta (p.full row) (z.b u) ((p.full row).t z.right) := by
  rw [Strip.stopOK,Bool.or_eq_true] at hc
  rcases hc with hw|hw
  · left
    rw [Nat.beq_eq.mp hw]
    change 1 ≤ (↑(4000:ℕ):ℝ)/↑(4000:ℕ)
    norm_num
  right
  let m := s.q z.right
  let f := Truncate.ordinary z.l z.r (t m)
  have hc : z.e*(10^81/4000 : ℕ) < f.coeff 0 := by
    have H := Nat.le_of_ble_eq_true hw
    rw [(digits hl m (Nat.zero_le 6)).1] at H
    exact H
  have hn : (z.e:ℝ) * ((↑(10^81/4000 : ℕ)):ℝ) < (f.coeff 0:ℝ) := by exact_mod_cast hc
  have hlt : z.finish < Truncate.value u f/10^81 := by
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right (constant_le f hu.1) (by positivity))
    exact rescale hn
  have hb : base z.l z.r u = z.b u := base_eq hl u
  rw [← hb] at hm ⊢
  obtain ⟨_,ht,_⟩ := Receipt.anchor h.valid h.header h.span hi hi
    (show 0 ≤ base z.l z.r u by rw [hb]; exact (Strip.prob hl hu).1) hm
  rw [← exactT] at ht
  exact hlt.trans_le ht

end Sharp.Windows.StripDP.Poly
