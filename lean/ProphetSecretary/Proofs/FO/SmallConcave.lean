module

public import ProphetSecretary.Proofs.FO.SmallCheckDefs
public import Mathlib.Tactic.Linarith

/-! Discrete slopes used to certify maxima of the integer entries from
free-order/supplement/small.py. Multiplication by the positive denominator
of a column leaves only an affine term and the sequence F or F₂. -/
@[expose] public section
namespace Sharp.FO.Small

def F (j : ℕ) : ℤ := ((j:ℤ)+1)*rowR j-100*(N:ℤ)*expLo (j+1)
def F₂ (j : ℕ) : ℤ := (j:ℤ)*rowR j-100*(N:ℤ)*expLo j

def Conc (f : ℕ → ℤ) (l r : ℕ) : Prop :=
  ∀ j, l ≤ j → j+2 ≤ r → f j + f (j+2) ≤ 2*f (j+1)

lemma Conc.tangent {f : ℕ → ℤ} {l r i j : ℕ} (hc : Conc f l r)
    (hi : l ≤ i) (h : i ≤ j) (hj : 0 < j) (hu : j ≤ r) :
    f i ≤ f j - ((j:ℤ)-i)*(f j - f (j-1)) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
    rcases hk.eq_or_lt with he | he
    · subst k
      linarith
    have hk' : 0 < k := by omega
    have hh := hc (k-1) (by omega) (by omega)
    rw [show k-1+2 = k+1 by omega, Nat.sub_add_cancel hk'] at hh
    have hs : f (k+1)-f k ≤ f k-f (k-1) := by linarith
    have hki : (i:ℤ) ≤ k := by exact_mod_cast hk
    linarith [ih hk' (by omega),mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hki)]

end Sharp.FO.Small
