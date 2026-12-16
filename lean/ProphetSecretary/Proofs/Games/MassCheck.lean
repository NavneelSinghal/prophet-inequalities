module

public import ProphetSecretary.Proofs.Games.MassGrid
public import ProphetSecretary.Proofs.Games.MassCover

namespace Sharp.PS.Mass
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Both closed halves of each split are checked. Appendices C and D use 12 terms
for the lower logarithm bound and 18 terms plus a tail bound for the upper one. -/
public theorem grid_checked :
    cover exclude 26 25000000 52205000 25000000 100000000 18000000 261100000 = true := by
  decide +kernel

end Sharp.PS.Mass
