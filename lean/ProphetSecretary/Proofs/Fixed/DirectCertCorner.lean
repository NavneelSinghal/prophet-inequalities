module

public import ProphetSecretary.Proofs.Fixed.DirectCertCornerTime
public import ProphetSecretary.Proofs.Fixed.DirectCertData
public import ProphetSecretary.Proofs.Fixed.DirectSweepFast
public import ProphetSecretary.Proofs.Fixed.DirectSweepOK
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Each row minimizes over mark endpoints after subtracting the larger
adjacent debit. Integrate these lower bounds by the trapezoid rule
and include the time, mark and rank errors before rounding down. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck

namespace Table

def least (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | i+1 => min (least f i) (f (i+1))

def score (g : Grid) (l a : ℤ) (w : Witness) (j : ℕ) :=
  let ρ := atRank l w.n j
  let rows := times l a ρ w.m
  let extra := correctionTerm ρ
  least (fun i => atMark w.m rows extra (g.edge i) - g.edgeLoss i) g.n

def accumulate (f : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,f 0)
  | j+1 =>
    let p := accumulate f j
    let x := f (j+1)
    (p.1+p.2+x,x)

def trapezoid (f : ℕ → ℤ) (n : ℕ) :=
  ((Q.exact (accumulate f n).1).byNat 2).byNat n

def error (g : Grid) (m : ℕ) :=
  ((Q.nat 6).byNat (24*m^2)).add
    (((Q.nat 7).mul ((Q.exact g.width).mul (Q.exact g.width))).byNat 8)

def penalty (l : ℤ) (n : ℕ) :=
  ((Q.exact l).mul (Q.exact l)).byNat (144*n^2)

def base (l a : ℤ) :=
  let v := ((((Q.exact l).mul (Q.exact a)).ex).sub (Q.nat 1)).div (Q.exact l)
  ((((Q.nat 1).sub cp).mul v).add (uBox l a Q.scale)).sub cp

def estimate (g : Grid) (l a : ℤ) (w : Witness) :=
  let r := trapezoid (Sweep.fastScore g l a w) w.n
  (base l a).add ((Q.exact l).mul ((r.sub (error g w.m)).sub (penalty l w.n)))

variable {g : Grid} {l a : ℤ} {w : Witness} {m n : ℕ}

private theorem least_le (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) : least f n ≤ f i := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hi]; exact le_rfl
  | succ n ih =>
    rw [least]
    rcases Nat.eq_or_lt_of_le hi with he|he
    · rw [he]; exact min_le_right _ _
    exact (min_le_left _ _).trans (ih (Nat.le_of_lt_succ he))

theorem score_le (hg : g.ok = true) (hm : 0 < w.m) (hn : 0 < w.n)
    (he : 2*(w.m:ℤ)*step w.m = Q.scale)
    {j i : ℕ} (ht : timeOK l a (atRank l w.n j) w.m = true) (hi : i ≤ g.n) :
    Q.val (score g l a w j) ≤
      timeValue (Q.val l) (Q.val a) (node (Q.val l) w.n j) ((g.cells hg).edge i) w.m -
        (g.cells hg).D ((g.cells hg).edge i) := by
  unfold score
  dsimp only
  refine (Q.val_le.mpr (least_le _ hi)).trans ?_
  rw [val_sub]
  exact sub_le_sub (time_le hm he (atRank_holds l hn j) ht _) (g.debit hg hi)

private theorem accumulate_eq (f : ℕ → ℤ) (n : ℕ) :
    Q.val (accumulate f n).1 =
      2 * ∑ j ∈ Finset.range n, (Q.val (f j) + Q.val (f (j+1)))/2 ∧
    (accumulate f n).2 = f n := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    simp only [accumulate,Q.val_add,ih.1,ih.2,Finset.sum_range_succ,and_true]
    ring

private theorem trap_holds (f : ℕ → ℤ) (hn : 0 < n) :
    (trapezoid f n).Holds (trap n (fun j => Q.val (f j))) := by
  have hh := ((Q.exact_holds (accumulate f n).1).byNat 2 (by decide)).byNat n hn
  rw [Nat.cast_ofNat,(accumulate_eq f n).1,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact hh

private theorem error_holds (hg : g.ok = true) (hm : 0 < m) :
    (error g m).Holds (deduction m (g.cells hg)) := by
  have hd := (Q.nat_holds 6).byNat (24*m^2) (by positivity)
  have he := ((Q.nat_holds 7).mul ((Q.exact_holds g.width).mul (Q.exact_holds g.width))).byNat 8
    (by decide)
  push_cast at hd he
  rw [← sq] at he
  exact hd.add he

theorem estimate_holds (hg : g.ok = true) (hm : 0 < w.m) (hn : 0 < w.n)
    (hl : (Q.exact l).positive = true) (he : ((Q.exact l).mul (Q.exact a)).expOK = true)
    (hu : uOK l a Q.scale = true) :
    (estimate g l a w).Holds ((1-Rank.cplus)*u (Q.val l) (Q.val a) +
      (affine (Q.val l) (Q.val a)).U 1 - Rank.cplus +
      Q.val l * (trap w.n (fun j => Q.val (Sweep.score g l a w j)) -
        deduction w.m (g.cells hg) - Q.val l^2/(144*(w.n:ℝ)^2))) := by
  rw [estimate, ← funext (Sweep.score_eq g l a w)]
  have ho : (Q.nat 1).Holds 1 := by simpa using Q.nat_holds 1
  have h₁ := ((((Q.exact_holds l).mul (Q.exact_holds a)).ex he).sub ho).div
    (Q.exact_holds l) hl
  have h₂ := uBox_sound hu
  rw [Q.val_scale] at h₂
  have hp := ((Q.exact_holds l).mul (Q.exact_holds l)).byNat (144*w.n^2) (by positivity)
  push_cast at hp
  rw [← sq] at hp
  exact ((((ho.sub cp_holds).mul h₁).add h₂).sub cp_holds).add
    ((Q.exact_holds l).mul (((trap_holds _ hn).sub (error_holds hg hm)).sub hp))

end Table

open Table

def corner (g : Grid) (l a q : ℤ) (w : Witness) : Bool :=
  decide (0 < w.m ∧ 0 < w.n ∧ 2*(w.m:ℤ)*step w.m = Q.scale ∧ w.n ≤ 1000) &&
  decide (0 < l ∧ l ≤ 65*10^38 ∧ 0 ≤ a ∧ a ≤ Q.scale) &&
  ((Q.exact l).mul (Q.exact a)).expOK && uOK l a Q.scale &&
  decide (q ≤ (estimate g l a w).lo)

theorem corner_sound {g : Grid} {l a q : ℤ} {w : Witness}
    (hg : g.ok = true) (hc : corner g l a q w = true) :
    Corner (Q.val l) (Q.val a) (g.cells hg) (Q.val q) := by
  simp only [corner,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hm,hn,hs,hn'⟩,hl,hL,ha,hA⟩,he⟩,hu⟩,hq⟩ := hc
  refine ⟨w.m,w.n,fun j => Q.val (Sweep.score g l a w j),hm,hn,?_,
    (Q.val_le.mpr hq).trans (estimate_holds hg hm hn (decide_eq_true hl) he hu).1⟩
  intro j hj i hi
  exact Sweep.score_le hg hm hn hs (Sweep.timeOK hl hL ha hA hm hn hs hn' j hj) hi

end Sharp.Fixed.Cert.Direct
