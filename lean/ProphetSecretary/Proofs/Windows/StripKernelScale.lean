module

public import ProphetSecretary.Proofs.Windows.StripKernelResidual
public import ProphetSecretary.Proofs.Windows.StripKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Restore the units of the cleared kernel inequalities. The same
moment correction is added at both ends of a bracket. -/

@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set

namespace Strip

def Q : ℝ := 2^50
def Y : ℝ := 10^81

variable (z : Strip)

def band (f g : Moments ℝ) : Kernel.Band where
  R := ⟨z.r0/Q,z.r1/Q⟩
  H := ⟨z.h0/Q,z.h1/Q⟩
  A := ⟨f.a/Y-z.ea/Q,g.a/Y-z.ea/Q⟩
  C := ⟨f.c/Y + (g.c-f.c)/Y*(z.ec/Q),g.c/Y + (g.c-f.c)/Y*(z.ec/Q)⟩
  T := ⟨f.t/Y-z.et/Q,g.t/Y-z.et/Q⟩

def b (u : ℝ) := lin u (z.l-1) (z.r-1) / 1000
def x (u : ℝ) := (lin u (z.l-1) (z.r-1)+1) / 1000
def off (u : ℝ) := square u z.k0 z.k1 z.k2 / Q
def speed (u : ℝ) := square u z.s0 z.s1 z.s2 / Q
def start := ((z.a:ℝ)+1)/4000
def finish := (z.e:ℝ)/4000
def lower : Ends := ⟨z.ll/Q,((z.ll:ℝ)-z.dl)/Q⟩
def debit (u : ℝ) := square u z.b0 z.b1 z.b2 / Q - 4

theorem speed_nonneg {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ z.speed u := by
  have h := hu.1
  have h' := sub_nonneg.mpr hu.2
  unfold speed square Q
  positivity

theorem complement (u : ℝ) (hl : 1 ≤ z.l) (hlr : z.l ≤ z.r) (hr : z.r ≤ 1000) :
    lin u (1000-z.l) (1000-z.r) = 1000 - (lin u (z.l-1) (z.r-1) + 1) := by
  unfold lin
  rw [Nat.cast_sub (hlr.trans hr),Nat.cast_sub hr,Nat.cast_sub hl,Nat.cast_sub (hl.trans hlr)]
  norm_num
  ring

end Strip

variable {z : Strip} {f g : Moments ℝ} {u : ℝ}

set_option maxHeartbeats 800000 in
theorem Cleared.control (hc : Cleared z f g u) (hu : u ∈ Icc (0:ℝ) 1)
    (hr : z.r0 ≤ z.r1) (hh : z.h0 ≤ z.h1) :
    (z.band f g).Control (z.x u) (z.b u) (z.off u) (z.speed u) z.start := by
  obtain ⟨_,_,_,_,d₀,d₁,h₀,h₁,hm,_⟩ := hc
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by unfold Strip.Q; positivity),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by unfold Strip.Q; positivity),
    z.speed_nonneg hu,?_,?_,?_,?_,?_⟩
  all_goals
    norm_num [Kernel.Band.denLine,Kernel.Band.numerator,Kernel.Band.affine,Strip.band,
      Strip.x,Strip.b,Strip.off,Strip.speed,Strip.start,Strip.Q,Strip.Y] at *
  · linarith only [d₀]
  · linarith only [d₁]
  · linarith only [h₀]
  · linarith only [h₁]
  · linarith only [hm]

set_option maxHeartbeats 800000 in
theorem Cleared.debit (hc : Cleared z f g u) (hl : 1 ≤ z.l)
    (hlr : z.l ≤ z.r) (hr : z.r ≤ 1000) :
    Kernel.DebitCheck (z.band f g) z.lower z.finish (z.x u) (z.debit u) := by
  obtain ⟨_,ht,he,_,_,_,_,_,_,hd⟩ := hc
  rw [z.complement u hl hlr hr] at hd
  norm_num [Kernel.DebitCheck,Strip.band,Strip.lower,Strip.finish,Strip.x,Strip.debit,
    Strip.Q,Strip.Y] at he hd ⊢
  exact ⟨by linarith only [ht],by linarith only [he],by linarith only [hd]⟩


/-- Position of the next left anchor, measured within this bracket. -/
def Strip.fraction (z : Strip) :=
  ((z.nxt-z.left:ℕ):ℝ) / ((z.right-z.left:ℕ):ℝ)

theorem Strip.fraction_unit (h : z.left < z.right) (hn : z.nxt ≤ z.right) :
    z.fraction ∈ Icc (0:ℝ) 1 := by
  have hw : (0:ℝ) < (↑(z.right-z.left:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hw.le,
    (div_le_one hw).mpr (Nat.cast_le.mpr (Nat.sub_le_sub_right hn _))⟩

theorem Cleared.overlap (hc : Cleared z f g u) (h : z.left < z.right) :
    (z.band f g).T.eval z.fraction ≤ z.finish := by
  obtain ⟨_,_,_,ho,_⟩ := hc
  have hw : (0:ℝ) < (↑(z.right-z.left:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  apply le_of_mul_le_mul_right _ hw
  change f.t * (↑(z.right-z.left:ℕ):ℝ) +
    (g.t-f.t) * (↑(z.nxt-z.left:ℕ):ℝ) ≤ _ * (↑(z.right-z.left:ℕ):ℝ) at ho
  have hz : z.fraction * (↑(z.right-z.left:ℕ):ℝ) = (↑(z.nxt-z.left:ℕ):ℝ) :=
    div_mul_cancel₀ _ hw.ne'
  rw [← hz] at ho
  norm_num [Strip.band,Ends.eval,line,Strip.finish,Strip.Q,Strip.Y] at ho ⊢
  linarith only [ho]

end Sharp.Windows.StripDP.Poly

namespace Sharp.Windows.StripDP.Kernel

/-- A debit certificate at the final time covers every earlier cell in
the block. Its feasible endpoints also satisfy the later time bound. -/
theorem DebitCheck.credit {a : Test} {i j : ℕ} {w : Band} {L : Ends}
    {time lo hi d s : ℝ} {c : Fee} (hc : DebitCheck w L time (a.u j) d)
    (ha : Setup a) (hi' : i < a.m) (hj : 0 < j) (hj' : j ≤ a.n)
    (hbr : Bracket a (a.u (j-1)) lo hi w) (hl : Lower a lo hi L)
    (hen : 1 ≤ hi ∨ time < theta a (a.u (j-1)) hi) (ht : a.t (i+1) ≤ time)
    (hs : 0 ≤ s) (hfee : c.credit ≤ s*d) :
    c.credit ≤ s*(1-(tables a).u j)*(tables a).debit i j := by
  have hn : 0 < (a.n:ℝ) := by exact_mod_cast hj.trans_le hj'
  have hu : a.u j ∈ unit := ⟨u_nonneg _ _,(div_le_one hn).mpr (by exact_mod_cast hj')⟩
  refine ha.debit_le hi' hj hs hj' ?_
  intro y hy
  have hp := ha.positive (t_unit hi').2 (u_nonneg _ _) hy
  have hd := hc.lower hbr hl hu hp (le_trans hy.2.2 ht) hen
  exact hfee.trans ((mul_le_mul_of_nonneg_left hd hs).trans_eq (by ring))

end Sharp.Windows.StripDP.Kernel
