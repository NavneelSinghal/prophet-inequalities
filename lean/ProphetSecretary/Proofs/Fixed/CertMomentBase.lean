module

public import ProphetSecretary.Proofs.Fixed.CertData
import Mathlib.Tactic.NormNum

/-! Signed interval versions of the moment primitives. The rate, mark,
and time arguments are exact endpoints at the common scale. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Mt
open IID.Middle Q

def shift (s a : ℤ) := max (s-a) 0

def pow (x : ℤ) : ℕ → Q
  | 0 => nat 1
  | n+1 => (pow x n).mul (exact x)

def ok (l s : ℤ) := (exact l).positive && ((exact l).neg.mul (exact s)).expOK

def expo (l s : ℤ) : ℕ → Q
  | 0 => ((nat 1).sub ((exact l).neg.mul (exact s)).ex).div (exact l)
  | n+1 => (((nat (n+1)).mul (expo l s n)).sub
      ((pow s (n+1)).mul ((exact l).neg.mul (exact s)).ex)).div (exact l)

def integI (l s : ℤ) (j : ℕ) :=
  (((pow s (j+1)).byNat (j+1)).sub (expo l s j)).div (exact l)
def integT (l s : ℤ) (j : ℕ) :=
  (((pow s (j+2)).byNat (j+2)).sub (integI l s j)).div (exact l)
def integE (l s : ℤ) (j : ℕ) :=
  ((integI l s j).sub (expo l s (j+1))).div (exact l)

def upOK (l a s : ℤ) := ok l s && ok l (shift s a)
def Up0 (l a s : ℤ) := (integT l s 0).add (integE l (shift s a) 0)
def Up1 (l a s : ℤ) :=
  ((integT l s 1).add (integE l (shift s a) 1)).add
    ((exact a).mul (integE l (shift s a) 0))

def prefU (l a s x : ℤ) :=
  (((exact x).mul (pow s 2)).byNat 2).sub (Up0 l a s)
def F (l a s x : ℤ) :=
  ((((exact x).mul (pow s 3)).byNat 6).sub ((exact s).mul (Up0 l a s))).add (Up1 l a s)

def prefOK (l a s : ℤ) := ok l s && ((exact l).mul (exact a)).expOK
def pref (l a s x : ℤ) (j : ℕ) :=
  let e := ((exact l).mul (exact a)).ex
  let u := (e.sub (nat 1)).div (exact l)
  ((((exact x).add u).mul (pow s (j+1))).byNat (j+1)).sub (e.mul (integI l s j))

def prefV (l a s x b : ℤ) :=
  if s ≤ b then ((nat 1).sub (exact b)).mul (pref l a s x 0)
  else (((pref l a s x 0).sub ((exact b).mul (pref l a b x 0))).sub
    (pref l a s x 1)).add (pref l a b x 1)

variable {l a s x b : ℤ}

theorem shift_eq (s a : ℤ) : val (shift s a) = pos (val s-val a) := by
  rw [shift,val_max,sub_eq_add_neg,val_add,val_neg,val_zero,pos,sub_eq_add_neg]

theorem pow_eq (s : ℤ) (n : ℕ) : (pow s n).Holds (val s^n) := by
  induction n with
  | zero => simpa [pow] using nat_holds 1
  | succ n ih => rw [pow,pow_succ]; exact ih.mul (exact_holds s)

theorem one : (nat 1).Holds 1 := by simpa using nat_holds 1

theorem expo_eq (h : ok l s = true) (j : ℕ) :
    (expo l s j).Holds (CheckMoment.expo (val l) (val s) j) := by
  obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp h
  have hh := ((exact_holds l).neg.mul (exact_holds s)).ex he
  induction j with
  | zero => exact (one.sub hh).div (exact_holds l) hl
  | succ j ih =>
    rw [CheckMoment.expo]
    have hn : (nat (j+1)).Holds ((j:ℝ)+1) := by simpa using nat_holds (j+1)
    exact ((hn.mul ih).sub ((pow_eq s _).mul hh)).div (exact_holds l) hl

theorem integI_eq (h : ok l s = true) (j : ℕ) :
    (integI l s j).Holds (CheckMoment.integI (val l) (val s) j) := by
  have hn := (pow_eq s (j+1)).byNat (j+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at hn
  exact (hn.sub (expo_eq h j)).div (exact_holds l) (Bool.and_eq_true_iff.mp h).1

theorem integT_eq (h : ok l s = true) (j : ℕ) :
    (integT l s j).Holds (CheckMoment.integT (val l) (val s) j) := by
  have hn := (pow_eq s (j+2)).byNat (j+2) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hn
  exact (hn.sub (integI_eq h j)).div (exact_holds l) (Bool.and_eq_true_iff.mp h).1

theorem integE_eq (h : ok l s = true) (j : ℕ) :
    (integE l s j).Holds (CheckMoment.integE (val l) (val s) j) :=
  ((integI_eq h j).sub (expo_eq h (j+1))).div (exact_holds l) (Bool.and_eq_true_iff.mp h).1

theorem Up0_eq (h : upOK l a s = true) :
    (Up0 l a s).Holds (CheckMoment.Up0 (val l) (val a) (val s)) := by
  obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp h
  rw [CheckMoment.Up0,← shift_eq]
  exact (integT_eq hl 0).add (integE_eq he 0)

theorem Up1_eq (h : upOK l a s = true) :
    (Up1 l a s).Holds (CheckMoment.Up1 (val l) (val a) (val s)) := by
  obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp h
  rw [CheckMoment.Up1,← shift_eq]
  exact ((integT_eq hl 1).add (integE_eq he 1)).add ((exact_holds a).mul (integE_eq he 0))

theorem prefU_eq (h : upOK l a s = true) (x : ℤ) :
    (prefU l a s x).Holds (CheckMoment.prefU (val l) (val a) (val s) (val x)) := by
  have hn := ((exact_holds x).mul (pow_eq s 2)).byNat 2 (by decide)
  rw [Nat.cast_ofNat] at hn
  exact hn.sub (Up0_eq h)

theorem F_eq (h : upOK l a s = true) (x : ℤ) :
    (F l a s x).Holds (CheckMoment.F (val l) (val a) (val s) (val x)) := by
  have hn := ((exact_holds x).mul (pow_eq s 3)).byNat 6 (by decide)
  rw [Nat.cast_ofNat] at hn
  exact (hn.sub ((exact_holds s).mul (Up0_eq h))).add (Up1_eq h)

theorem pref_eq (h : prefOK l a s = true) (x : ℤ) (j : ℕ) :
    (pref l a s x j).Holds (CheckMoment.pref (val l) (val a) (val s) (val x) j) := by
  obtain ⟨hs,he⟩ := Bool.and_eq_true_iff.mp h
  have hex := ((exact_holds l).mul (exact_holds a)).ex he
  have hu := (hex.sub one).div (exact_holds l) (Bool.and_eq_true_iff.mp hs).1
  have hm := (((exact_holds x).add hu).mul (pow_eq s (j+1))).byNat (j+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at hm
  exact hm.sub (hex.mul (integI_eq hs j))

theorem prefV_eq (hs : prefOK l a s = true) (hb : prefOK l a b = true) (x : ℤ) :
    (prefV l a s x b).Holds (CheckMoment.prefV (val l) (val a) (val s) (val x) (val b)) := by
  simp only [prefV,CheckMoment.prefV,val_le]
  split
  · exact (one.sub (exact_holds b)).mul (pref_eq hs x 0)
  exact (((pref_eq hs x 0).sub ((exact_holds b).mul (pref_eq hb x 0))).sub
    (pref_eq hs x 1)).add (pref_eq hb x 1)

end Sharp.Fixed.Cert.Mt
