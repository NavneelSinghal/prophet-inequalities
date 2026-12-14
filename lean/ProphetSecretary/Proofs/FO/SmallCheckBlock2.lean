module

public import ProphetSecretary.Proofs.FO.SmallCheckBlock1

@[expose] public section
open Real Set
namespace Sharp.FO.Small


set_option maxHeartbeats 1500000 in
theorem query26 : queries 26 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query27 : queries 27 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query29 : queries 29 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query31 : queries 31 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query35 : queries 35 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem query42 : queries 42 = true := by decide +kernel

end Sharp.FO.Small
