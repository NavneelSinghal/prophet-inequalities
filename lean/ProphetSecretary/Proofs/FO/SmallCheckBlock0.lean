module

public import ProphetSecretary.Proofs.FO.SmallCheckQueries

@[expose] public section
open Real Set
namespace Sharp.FO.Small


set_option maxHeartbeats 1500000 in
theorem query11 : queries 11 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query14 : queries 14 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query16 : queries 16 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query17 : queries 17 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query18 : queries 18 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query19 : queries 19 = true := by decide +kernel

end Sharp.FO.Small
