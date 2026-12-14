module

public import ProphetSecretary.Thresholds

@[expose] public section
noncomputable section
namespace Sharp.Fixed

/-- The coefficient of the cutoff equation for the original log measure. -/
def rawG (E : Normal) := 1 + (E.KO - E.rate*E.d)

end Sharp.Fixed
