"""Read a raised-stream witness and compute the bounds at its subdivision points."""
from dataclasses import dataclass
from pathlib import Path
import re
from fixed_cert import Bin, Node, Prices, Q, S, cost

GENERATED = Path("ProphetSecretary/Proofs/Fixed/RaisedGenerated")


@dataclass
class Raised:
    l: Q
    a: Q
    z: Q
    root: tuple[int, ...]
    nodes: list[Node]
    bins: list[Bin]

    def box(self):
        return "⟨" + ",".join(q.lean() for q in (self.l, self.a, self.z)) + "⟩"


def parse_leaf(path):
    """Read the literal Leaf emitted by fixed_cert.Tree, without rerunning search."""
    data = path.read_text().split(" : Leaf := ", 1)[1].split("\ntheorem ", 1)[0].strip()
    header, rest = data.split(",[", 1)
    if not rest.endswith("]⟩"):
        raise ValueError(f"unrecognized leaf format in {path}")
    node_text, bin_text = rest[:-2].split("],[")

    def ints(line):
        return tuple(map(int, re.findall(r"-?\d+", line)))

    l0, l1, a0, a1, z0, z1, r, h, u, v = ints(header)
    nodes = [Node(*ints(line)) for line in node_text.strip().splitlines()]
    bins = [Bin(Q(lo, hi), w) for lo, hi, w in map(ints, bin_text.strip().splitlines())]
    if nodes[0].x != 0 or nodes[-1].y != S or any(
            n.y != m.x for n, m in zip(nodes, nodes[1:])):
        raise ValueError("nonconsecutive mark intervals")
    return Raised(Q(l0, l1), Q(a0, a1), Q(z0, z1), (r, h, u, v), nodes, bins)


def node_costs(leaf):
    q = Q(-leaf.l.hi).ex().lo
    return [cost(q, leaf.a.lo, n.ru2, max(n.ru2, n.hu2)) for n in leaf.nodes]


def prepared_values(leaf, costs, start, stop):
    # Cert.fee adds the early-mark adjustment, so it is absent from prof here.
    top = Prices(leaf.l.lo, leaf.a.lo)
    bot = Prices(leaf.l.hi, leaf.a.hi)
    return [(*leaf.nodes[i].coeff(top, bot), costs[i]) for i in range(start, stop)]


def boundary_credits(leaf, costs, b, cuts):
    """Compute each requested credit by one right-to-left pass, starting at zero."""
    p = S - Q(-b.k.hi).ex().lo
    cuts = set(cuts)
    size = len(leaf.nodes)
    if not cuts or min(cuts) < 0 or max(cuts) > size or p <= 0:
        raise ValueError("invalid cut or bin")
    result = {size: 0} if size in cuts else {}
    credit = 0
    for i in range(size - 1, min(cuts) - 1, -1):
        n = leaf.nodes[i]
        if n.y <= leaf.z.lo:
            rate = min(5*S, max(0, costs[i].lo)*S//p)
            credit += (n.y-n.x)*rate//S
        if i in cuts:
            result[i] = credit
    return result


def lean_list(items):
    return "[\n  " + ",\n  ".join(items) + "]"
