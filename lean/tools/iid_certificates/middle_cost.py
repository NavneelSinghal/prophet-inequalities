"""Build and evaluate the arithmetic graph for the two middle-rate equations."""
from functools import lru_cache
import re
from iid_certificates.middle_check import S, field, pt, one, zero


def graph(first, order):
    """Topologically numbered expressions, sharing equal subexpressions."""
    nodes = {}

    @lru_cache(None)
    def intern(e):
        args = e.args if e.op in ("time", "const", "state") else tuple(map(intern, e.args))
        return nodes.setdefault((e.op, *args), len(nodes))

    roots = list(map(intern, field(first, order)))
    return list(nodes), roots


def evaluate(node, values, n, time, state):
    op, a, *args = node
    if op == "state":
        return state[a][:n]
    if op == "const":
        return [pt(a)] + [zero]*(n-1)
    if op == "time":
        return [time, one] + [zero]*(n-2)
    x = values[a]
    out = []
    for j in range(n):
        if op == "neg":
            v = -x[j]
        elif op == "exp":
            v = x[0].ex() if not j else sum(
                (pt((i+1)*S)*x[i+1]*out[j-1-i] for i in range(j)), zero).by(j)
        else:
            y = values[args[0]]
            if op == "add":
                v = x[j] + y[j]
            elif op == "mul":
                v = sum((x[i]*y[j-i] for i in range(j+1)), zero)
            elif op == "div":
                v = (x[j] - sum((out[i]*y[j-i] for i in range(j)), zero))/y[0]
            else:
                raise ValueError(op)
        out.append(v)
    return out


def balanced(items):
    if len(items) == 1:
        return items[0]
    mid = len(items)//2
    return f"(Bool.and {balanced(items[:mid])} {balanced(items[mid:])})"

PACKED = """def unpack (n : Nat) : Int := Int.ofNat (n % (2^144)) - (2^143)
def decodeRow (data : Nat) : Series := fun j =>
  ⟨unpack (data >>> (288*j)), unpack (data >>> (288*j+144))⟩"""


def pack(line):
    head, tail = line.split("readRow #[")
    coeffs = [int(x) for x in re.findall(r"-?\d+", tail)]
    bits = 144
    offset = 1 << (bits-1)
    assert all(-offset <= x < offset for x in coeffs)
    data = sum((x+offset) << (i*bits) for i,x in enumerate(coeffs))
    for i,x in enumerate(coeffs):
        assert ((data >> (i*bits)) % (2**bits)) - offset == x
    return f"{head}decodeRow {data}"
