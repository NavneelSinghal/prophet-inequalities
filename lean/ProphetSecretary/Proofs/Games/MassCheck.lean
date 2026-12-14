module

public import ProphetSecretary.Proofs.Games.MassGrid
public import ProphetSecretary.Proofs.Games.MassCover

namespace Sharp.PS.Mass
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Both end faces of each split are checked. The original paper's logarithm
expansion is replaced by the one already proved for the price comparison. -/
public theorem grid_checked :
    cover exclude 26 25000000 52205000 25000000 100000000 18000000 261100000 = true := by
  decide +kernel

end Sharp.PS.Mass
