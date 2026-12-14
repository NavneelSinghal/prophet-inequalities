module

public import ProphetSecretary.Proofs.IID.CommonLog
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.IID.Common.FP

structure Box where
  l : ℕ
  u : ℕ

namespace Box
def atN (n : ℕ) : Box := ⟨n,n⟩
def one := atN S
def add (a b : Box) : Box := ⟨a.l+b.l,a.u+b.u⟩
def sub (a b : Box) : Box := ⟨a.l-b.u,a.u-b.l⟩
def mul (a b : Box) : Box := ⟨dn a.l b.l,up a.u b.u⟩
def div (a b : Box) : Box := ⟨lo a.l b.u,hi a.u b.l⟩
def half (a : Box) : Box := ⟨a.l/2,ce a.u 2⟩
def ratio (a : Box) : Box := a.div (one.add a)
def log1 (a : Box) : Box := ⟨logLower a.ratio.l,logUpper a.ratio.u⟩

def Holds (a : Box) (x : ℝ) : Prop := val a.l ≤ x ∧ x ≤ val a.u
theorem atN_holds (n : ℕ) : (atN n).Holds (val n) := ⟨le_rfl,le_rfl⟩
theorem one_holds : one.Holds 1 := ⟨val_one.le,val_one.ge⟩

namespace Holds
variable {a b : Box} {x y : ℝ}
theorem nonneg (ha : a.Holds x) : 0 ≤ x := (nn _).trans ha.1
theorem add (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  simpa only [Holds,Box.add,val_add] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)
theorem sub (ha : a.Holds x) (hb : b.Holds y) (h : y ≤ x) : (a.sub b).Holds (x-y) :=
  ⟨sub_dn ha.1 hb.2 (sub_nonneg.mpr h),sub_up ha.2 hb.1⟩
theorem mul (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) :=
  ⟨dn_of ha.1 hb.1,up_of ha.2 hb.2 hb.nonneg⟩
theorem div (ha : a.Holds x) (hb : b.Holds y) (hl : 0 < b.l) : (a.div b).Holds (x/y) :=
  ⟨lo_of ha.1 hb.2 ((val_pos.mpr hl).trans_le hb.1),hi_of ha.2 hb.1 (val_pos.mpr hl)⟩
theorem half (ha : a.Holds x) : a.half.Holds (x/2) := by
  have h := div_le_div_of_nonneg_right ha.1 (Nat.cast_nonneg (2:ℕ))
  have k := div_le_div_of_nonneg_right ha.2 (Nat.cast_nonneg (2:ℕ))
  simpa only [Holds,Box.half,Nat.cast_ofNat] using
    And.intro ((floor_le a.l 2).trans h) (k.trans (le_ce a.u 2))
theorem log1 (ha : a.Holds x) (hu : a.ratio.u < S) :
    a.log1.Holds (log (1+x)) := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one ha.nonneg
  have hr : a.ratio.Holds (x/(1+x)) :=
    ha.div (one_holds.add ha) (Nat.add_pos_left S_nat _)
  have he : val a.ratio.u < 1 := (val_lt.mpr hu).trans_eq val_one
  have hl : log (1+x) = -log (1-x/(1+x)) := by
    rw [show 1-x/(1+x) = (1+x)⁻¹ by field_simp; ring,log_inv,neg_neg]
  rw [hl]
  exact ⟨log_lower hr.1 (hr.2.trans_lt he),log_upper hr.2 he⟩
end Holds
end Box

def g : ℝ := 0.722635390
def target : Box := Box.atN 722635390000000000
theorem target_holds : target.Holds g := by
  norm_num [target,Box.atN,Box.Holds,val,S,g]
theorem g_mem : g ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num [g]

end Sharp.IID.Common.FP
