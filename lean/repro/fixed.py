"""Generate the two fixed-offer comparisons from lean/.

fixed-graph.txt supplies the arithmetic expressions for choosing sign lemmas.
fixed-plan.json specifies the raised subdivisions, tangent choices and the
first 153 direct bounds. Lean checks the bounds and the rectangle covers."""
import json
import sys
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

sys.path.insert(0, str(Path("tools").absolute()))

import direct_assembly
from fixed_offer import direct_bins
import direct_cert
from fixed_offer import direct_corners
from fixed_offer import direct_preflight
import fixed_cert
from fixed_offer import fixed_compact34
from fixed_offer import fixed_graph
from fixed_offer import fixed_leaf
from fixed_offer import fixed_nat_leaf
from fixed_offer import fixed_node_modules
from fixed_offer import fixed_node_proofs
import raised_complete
from fixed_cert import Bin, PAD, Prices, Q, S
from fixed_offer.fixed_leaf import DEST, write_once


estimate_duration = Prices.duration


@lru_cache(maxsize=32768)
def duration(prices, x, spent=False):
    """Choose adjacent grid points using the fixed-point price bounds."""
    # The original search uses floating point to suggest a starting point.
    # Uniquely fix the lower endpoint at the last grid point whose price
    # upper bound is <= x. The upper endpoint is its successor, capped at 1.
    lo, _ = estimate_duration(prices, x, spent)
    price = prices.v if spent else prices.u
    assert lo % PAD == 0 and price(lo).hi <= x
    while lo < S and price(lo + PAD).hi <= x:
        lo += PAD
    hi = min(S, lo + PAD)
    assert hi == S or x <= price(hi).lo
    return lo, hi


class RaisedInput:
    """Supply the original tools with one in-memory RaisedGenerated leaf."""

    parent = DEST.parent

    def __init__(self, i, row, weights):
        # Endpoints are in units of 10^-8. Each bin ends at a multiple
        # of 1/4096 of the rate upper bound and begins at the preceding end.
        l, L, a, A, n, bins = row
        leaf = fixed_cert.Leaf(Q(l*PAD, L*PAD), Q(a*PAD, A*PAD), n)
        leaf.bins = []
        lo = 0
        for end, weight in bins:
            hi, remainder = divmod(end * leaf.l.hi, 4096)
            assert remainder == 0 and lo < hi
            leaf.bins.append(Bin(Q(lo, hi), weights[weight]))
            lo = hi
        assert lo == leaf.l.hi
        self.filename = f"RaisedL{i}.lean"
        self.text = fixed_cert.Tree.leaf(f"L{i}", leaf) + "end RaisedWitness\n"

    def __truediv__(self, filename):
        assert filename == self.filename
        return self

    def read_text(self):
        return self.text


def raised(i, plan, graph):
    source = RaisedInput(i, plan["raised"][str(i)], plan["raised_weights"])
    # RaisedAssembly imports two small leaves using the earlier FastBins proofs.
    if i in (0, 5):
        fixed_leaf.GENERATED = source
        write_once(DEST / source.filename, fixed_leaf.generate(i))
        return
    for module in (fixed_graph, fixed_node_proofs, fixed_nat_leaf, fixed_compact34):
        module.GENERATED = source
    fixed_node_modules.generate("high", graph, i)
    if i in COMPACT:
        write_once(DEST / f"RaisedCompact{i}.lean", fixed_compact34.generate(64, False, i))
    else:
        write_once(DEST / source.filename, fixed_nat_leaf.generate(i))


def direct(i, trial, bounds, graph, tables, sweep):
    l, a, *grid = trial
    leaf = direct_cert.Leaf(*trial, sweep=sweep)
    sweep.release(*trial)
    q = bounds[i] if i < len(bounds) else leaf.q
    assert leaf.q >= q > direct_cert.MARGIN + direct_cert.penalty(l, a).hi

    # The existing generators call leaf(path, index) to read one record
    # from a checkpoint. Pass the same data in memory as we generate it.
    def record(path, index):
        assert index == i
        key = (l.lo, l.hi, a.lo, a.hi, *grid)
        bins = [(b.k.lo, b.k.hi, b.w) for b in leaf.bins]
        return key, (leaf.nodes, leaf.losses, bins, q)

    for module in (fixed_graph, fixed_node_proofs, direct_bins, direct_corners):
        module.leaf = record
    fixed_node_modules.generate("low", graph, i)
    write_once(DEST.parent / "DirectBins" / f"D{i:03}.lean", direct_bins.emit(i))
    direct_corners.generate(i, tables)


COMPACT = range(28, 37)


def main():
    plan = json.loads(Path("repro/fixed-plan.json").read_text())
    graphs = fixed_graph.read(Path("repro/fixed-graph.txt"))
    Prices.duration = duration
    # Compile each arithmetic graph only once for all its leaves.
    programs = {id(g): fixed_graph.run(g) for g in graphs.values()}
    fixed_node_modules.run = lambda graph: programs[id(graph)]
    for directory in (fixed_node_modules.dest, DEST, DEST.parent / "DirectBins", direct_corners.OUT):
        directory.mkdir(exist_ok=True)

    for i in range(78):
        raised(i, plan, graphs["high"])
    write_once(DEST.parent / "RaisedComplete.lean", raised_complete.source(COMPACT))

    trials, _ = direct_preflight.plan_and_header()
    bounds = plan["direct_prefix_bounds"]
    assert len(trials) == direct_assembly.N and len(bounds) == direct_preflight.PREFIX
    sweep = direct_cert.Sweep(trials)
    tables = {}
    for i, trial in enumerate(trials):
        direct(i, trial, bounds, graphs["low"], tables, sweep)
    direct_assembly.write("DirectComplete", direct_assembly.complete())


if __name__ == "__main__":
    main()
