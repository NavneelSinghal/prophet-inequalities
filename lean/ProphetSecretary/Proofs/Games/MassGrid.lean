module

public import ProphetSecretary.Proofs.Games.MassIntegrals
public import ProphetSecretary.Proofs.Games.MassImprove
public import ProphetSecretary.Proofs.Games.MassRatio
public import ProphetSecretary.Proofs.Prices.Rates

/-! Appendix C splits boxes in q (the probability of no ordinary success),
q̄ (its limiting value with the trial label omitted, if any), and a (the lower
endpoint of positive ordinary amounts). Prices.Cert supplies the logarithm bounds. -/
@[expose] public section
namespace Sharp.PS.Mass
open Sharp.Prices.Cert

def capUpper (x : ℕ) := hi (up 72300000 (2*S-x)) 55400000

def terms (x y r s a b D : ℕ) : Bool :=
  let V := capUpper x
  let P := up 45000000 y
  let T := up (up 72300000 P) s
  let E := 2*m2 (up P (b-D))
  let Y := lowerB (min S (a-up V (S-r)))
  let J := lowerI a (S+up V (logUpper (S-r)))
  let H := factor (r-y) T E Y
  decide (T ≤ 18000000) && (decide (T < dn H Y) || decide (up T (b-D) < dn H J))

def exclude (x y r s a b : ℕ) : Bool :=
  let D := improve x (logLower (S-y)) a 4
  decide (s < x) || decide (b ≤ D) || (decide (0 < r) && terms x y r s a b D)

end Sharp.PS.Mass
