module

public import ProphetSecretary.Proofs.FO.SmallMaximum
public import ProphetSecretary.Proofs.FO.SmallCheckSums

/-! The numerical unrestricted upper bound in free-order.tex:1995–1998. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small

theorem full_bound (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) :
    full grid grid cells ≤ 0.21548271207093034812 :=
  full_bound_of_sum hg sumA_total

end Sharp.FO.Small
