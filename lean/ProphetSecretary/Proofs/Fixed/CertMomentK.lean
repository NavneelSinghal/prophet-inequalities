module

public import ProphetSecretary.Proofs.Fixed.CertMomentBase

/-! The spent-price moment uses only comparisons between exact times,
including the shifted lower endpoint in its last correction. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Mt
open IID.Middle Q

def psi (l a x t : ℤ) := ((exact t).mul (pref l a t x 0)).sub (pref l a t x 1)

def psi2 (l a x t : ℤ) :=
  ((((pow t 2).mul (pref l a t x 0)).add (pref l a t x 2)).byNat 2).sub
    ((exact t).mul (pref l a t x 1))

def tail (l a x w b : ℤ) :=
  if b < w then
    ((((exact w).add (exact b)).mul ((pref l a w x 1).sub (pref l a b x 1))).sub
      (((exact w).mul (exact b)).mul ((pref l a w x 0).sub (pref l a b x 0)))).sub
        ((pref l a w x 2).sub (pref l a b x 2))
  else nat 0

def K (l a r h c x b : ℤ) :=
  let w := shift r c
  let v := shift h c
  if h ≤ b then ((nat 1).sub (exact b)).mul (psi l a x v)
  else
    let m := ((exact (shift r b)).mul (psi l a x w)).add (psi2 l a x v)
    let e := m.sub (psi2 l a x (shift (max r b) c))
    (e.add (((nat 1).sub (exact h)).mul (psi l a x v))).sub (tail l a x w b)

def KOK (l a r h c b : ℤ) :=
  prefOK l a (shift r c) && prefOK l a (shift h c) &&
    prefOK l a (shift (max r b) c) && prefOK l a b

variable {l a x t r h w c b : ℤ}

theorem psi_eq (ht : prefOK l a t = true) (x : ℤ) :
    (psi l a x t).Holds (CheckMoment.psi (val l) (val a) (val x) (val t)) :=
  ((exact_holds t).mul (pref_eq ht x 0)).sub (pref_eq ht x 1)

theorem psi2_eq (ht : prefOK l a t = true) (x : ℤ) :
    (psi2 l a x t).Holds (CheckMoment.psi2 (val l) (val a) (val x) (val t)) := by
  have hn := (((pow_eq t 2).mul (pref_eq ht x 0)).add (pref_eq ht x 2)).byNat 2 (by decide)
  rw [Nat.cast_ofNat] at hn
  exact hn.sub ((exact_holds t).mul (pref_eq ht x 1))

theorem K_eq (hk : KOK l a r h c b = true) (x : ℤ) :
    (K l a r h c x b).Holds
      (CheckMoment.K (val l) (val a) (val r) (val h) (val c) (val x) (val b)) := by
  simp only [KOK,Bool.and_eq_true] at hk
  obtain ⟨⟨⟨hw,hv⟩,hm⟩,hb⟩ := hk
  simp only [K,CheckMoment.K,← shift_eq,← val_max,val_le,val_lt]
  split
  · exact (one.sub (exact_holds b)).mul (psi_eq hv x)
  have he := (exact_holds (shift r b)).mul (psi_eq hw x)
  have hj := he.add (psi2_eq hv x)
  refine ((hj.sub (psi2_eq hm x)).add
    ((one.sub (exact_holds h)).mul (psi_eq hv x))).sub ?_
  unfold tail
  split
  · let w := exact_holds (shift r c)
    have hd (j : ℕ) := (pref_eq hw x j).sub (pref_eq hb x j)
    exact (((w.add (exact_holds b)).mul (hd 1)).sub
      ((w.mul (exact_holds b)).mul (hd 0))).sub (hd 2)
  simpa using nat_holds 0

end Sharp.Fixed.Cert.Mt
