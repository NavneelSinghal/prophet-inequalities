module

public import ProphetSecretary.FreeOrder

@[expose] public section

namespace Sharp.FO.Large

/-- Integer units used in free-order/supplement/large.py. -/
def scale : ℕ := 10^26
def step : ℕ := scale / 1000

end Sharp.FO.Large
