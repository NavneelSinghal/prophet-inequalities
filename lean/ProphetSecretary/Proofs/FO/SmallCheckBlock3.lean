module

public import ProphetSecretary.Proofs.FO.SmallCheckBlock2

@[expose] public section
open Real Set
namespace Sharp.FO.Small


set_option maxHeartbeats 1500000 in
theorem query57 : queries 57 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query101 : queries 101 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query254 : queries 254 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query255 : queries 255 = true := by decide +kernel

end Sharp.FO.Small
