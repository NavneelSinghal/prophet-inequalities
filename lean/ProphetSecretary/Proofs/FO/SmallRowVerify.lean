module

public import ProphetSecretary.Proofs.FO.SmallRowCheck

@[expose] public section
namespace Sharp.FO.Small.Row

theorem all_checks : verify test 12 0 := by decide +kernel

theorem test_row {i : ℕ} (hi : i < last) : test i = true :=
  verify_rows all_checks i hi

end Sharp.FO.Small.Row
