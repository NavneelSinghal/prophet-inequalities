module

public import ProphetSecretary.Proofs.Windows.StripKernelBill
public import ProphetSecretary.Proofs.Windows.StripNatFeePay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper price and lower credit at each probability, using the same
quadratic interpolation as the recurrence. At probability one the credit
vanishes regardless of the rounded debit stored in the strip. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set Single Kernel
open Sharp.Windows.Strip TimeHinge
set_option maxHeartbeats 600000

variable {p : Input} {row : Row} {z : Poly.Strip} {u v : ℝ} {D : Bool} {i j : ℕ}
  {q : PricePair} {s : PriceBook}

theorem Strip.affine (p : Input) (row : Row) (z : Poly.Strip) (u : ℝ)
    (he : z.a < z.e) (ht : tick i = line v (tick z.a) (tick (z.e-1))) :
    z.off u + z.speed u*((p.full row).t (i+1)-z.start) =
    surface u v (ends z z.k0 z.s0) (ends z z.k1 z.s1) (ends z z.k2 z.s2) := by
  have hh : (p.full row).t (i+1)-z.start = v*(z.finish-z.start) := by
    change (↑(i+1:ℕ):ℝ)/↑(4000:ℕ)-_ = _
    unfold tick line at ht
    rw [Nat.cast_sub (show 1 ≤ z.e by omega),Nat.cast_one] at ht
    unfold Strip.finish Strip.start
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linarith only [ht]
  rw [hh]
  unfold surface ends Ends.eval line off speed square quad
  ring

theorem Strip.credit {A B C : Fee} {m : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (h₀ : A.credit ≤ m*((z.b0:ℝ)/Strip.Q-4))
    (h₁ : B.credit ≤ m*((z.b1:ℝ)/Strip.Q-4))
    (h₂ : C.credit ≤ m*((z.b2:ℝ)/Strip.Q-4)) :
    (Fee.blend u A B C).credit ≤ m*z.debit u := by
  refine le_trans (Poly.quad_mono hu h₀ h₁ h₂) ?_
  unfold quad debit square
  exact le_of_eq (by ring)

structure Priced (p : Input) (row : Row) (z : Poly.Strip) (q : PricePair) (s : PriceBook) : Prop where
  valid : (p.full row).valid
  book : s.Valid p
  complete : Complete (p.full row) z
  check : q.check p s z.a (z.e-1) z.l z.r = true

theorem Priced.inside (h : Priced p row z q s) (hu : u ∈ Icc (0:ℝ) 1)
    (ha : z.a ≤ i) (hi : i ≤ z.e-1) (hj : 0 < j) (hj' : j ≤ 1000)
    (hw : (p.full row).u j = line u (PackedPrice.prob z.l) (PackedPrice.prob z.r))
    (ht : tick i = line v (tick z.a) (tick (z.e-1))) (hv : v ∈ Icc (0:ℝ) 1)
    {A B C : Fee} {m : ℝ} (hm : 0 ≤ m)
    (h₀ : Pays A (ends z z.k0 z.s0) q.left.ends ∧ A.credit ≤ m*((z.b0:ℝ)/Strip.Q-4))
    (h₁ : Pays B (ends z z.k1 z.s1) (q.middle z.a z.l z.r) ∧ B.credit ≤ m*((z.b1:ℝ)/Strip.Q-4))
    (h₂ : Pays C (ends z z.k2 z.s2) q.right.ends ∧ C.credit ≤ m*((z.b2:ℝ)/Strip.Q-4)) :
    (p.full row).charge D i j ≤ line v (Fee.blend u A B C).first (Fee.blend u A B C).last ∧
    (Fee.blend u A B C).credit ≤ m*(1-(p.full row).u j)*(p.full row).debit i j := by
  have hd := Strip.credit (z:=z) hu h₀.2 h₁.2 h₂.2
  obtain ⟨hb,hc⟩ := h.complete.bound (D:=D) hu ha hi hj hj' hw hm hd
  rw [z.affine p row u h.complete.range.2.1 ht] at hb
  exact ⟨PricePair.charge h.valid h.book h.check ha hi hj hu hv hw ht hb h₀.1 h₁.1 h₂.1,hc⟩

theorem Priced.right (h : Priced p row z q s) (ha : z.a ≤ i) (hi : i ≤ z.e-1)
    (ht : tick i = line v (tick z.a) (tick (z.e-1))) (hv : v ∈ Icc (0:ℝ) 1)
    {c : Fee} (hc : Pays c (ends z z.k2 z.s2) q.right.ends) :
    (p.full row).charge D i z.r ≤ line v c.first c.last := by
  have H := h.complete.range
  have hj : 0 < z.r := H.1.1.trans H.1.2.1
  have he : (p.full row).u z.r = line 1 (PackedPrice.prob z.l) (PackedPrice.prob z.r) := by
    simp [line]
    change (z.r:ℝ)/↑(1000:ℕ) = (z.r:ℝ)/1000
    rw [Nat.cast_ofNat]
  have hb := (h.complete.bound (D:=D) (u:=1) (c:=⟨0,0,0,0⟩) ⟨zero_le_one,le_rfl⟩ ha hi
    hj H.1.2.2 he (le_refl 0) (by simp)).1
  rw [z.affine p row 1 H.2.1 ht] at hb
  simp only [surface,quad,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,
    one_pow,one_mul,zero_add] at hb
  have hp := Quote.sound h.valid h.book.jumps h.book.areas (Bool.and_eq_true_iff.mp h.check).2 ha hi ht hv
  apply charge_knot hj hv hb _ hc
  change _ ≤ Grid.J _ (tick i) ((z.r:ℝ)/↑(1000:ℕ))
  rw [Nat.cast_ofNat]
  exact hp

end Sharp.Windows.StripDP.Poly
