module

public import ProphetSecretary.Proofs.Windows.StripProfileBatch
import Mathlib.Tactic.Linarith

/-! The saved moving minima are checked in their original units.
For each k it suffices to check the last row that uses k and each
row immediately preceding a decrease of the minimum. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Input
open StripChord WeightsMesh

def stopAt (base : Bool) (k : ℕ) :=
  min 3999 (((k+1:ℤ)*S-1)/(S-gInt base)).toNat

def omegaItem (p : Input) (r : Row) (k : ℕ) :=
  let e := stopAt r.base k
  (decide (p.omega (k-1) ≤ p.omega k) || p.boundOK r (k-1)) &&
  decide (e < 4000 ∧ (e:ℤ)*(S-gInt r.base) < (k+1:ℤ)*S ∧
    (e = 3999 ∨ (k+1:ℤ)*S ≤ (e+1:ℤ)*(S-gInt r.base)) ∧
    4000*p.omega e ≤ (k:ℤ)*p.weight k)

variable {p : Input} {r : Row}

theorem moving (h : Span (p.omegaItem r) 0 4000) (j : ℕ) (hj : j < 4000) :
    p.boundOK r j = true := by
  simp only [Span,omegaItem,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  simp only [boundOK,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro k hk
  have hk' : k < 4000 := by omega
  have nn : 0 ≤ S-gInt r.base := by unfold gInt; split <;> norm_num [S]
  obtain ⟨_,he,helf,he',hc⟩ := h k (Nat.zero_le k) hk'
  rcases le_or_gt j (stopAt r.base k) with hu|hu
  · right
    have hm : ∀ i, j ≤ i → i ≤ stopAt r.base k →
        4000*p.omega i ≤ (k:ℤ)*p.weight k → 4000*p.omega j ≤ (k:ℤ)*p.weight k := by
      intro i
      induction i with
      | zero =>
        intro hl _ ht
        rwa [show j = 0 by omega]
      | succ i ih =>
        intro hl hi ht
        rcases hl.eq_or_lt with hh|hl
        · rwa [hh]
        apply ih (by omega) (by omega)
        rcases (h (i+1) (Nat.zero_le _) (by omega)).1 with hm|hb
        · exact (mul_le_mul_of_nonneg_left hm (by decide : (0:ℤ) ≤ 4000)).trans ht
        simp only [boundOK,List.all_eq_true,List.mem_range,decide_eq_true_eq,Nat.add_sub_cancel] at hb
        exact (hb k (by omega)).resolve_left (not_le_of_gt
          ((mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega : i ≤ stopAt r.base k)) nn).trans_lt helf))
    exact hm _ hu le_rfl hc
  · left
    rcases he' with he'|he'
    · omega
    exact he'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (stopAt r.base k:ℤ)+1 ≤ j) nn)

theorem weight_test (hi : Span p.item 0 4000) (ho : Span (p.omegaItem r) 0 4000)
    (hc : p.chargeOK = true) :
    Checks (p.test r) (scaled p.weight) (scaled p.ratio) (scaled p.omega) :=
  checks (fun i hl => hi i (Nat.zero_le _) hl) hc (moving ho)

end Sharp.Windows.Strip.Input
