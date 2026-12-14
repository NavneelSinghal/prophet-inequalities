"""Generate direct comparison witnesses for Sharp.Fixed.Cert.Direct.

Use python3 -B tools/direct_cert.py --help. Arithmetic follows DirectCert.
The choices of witness and grid are external to
the Lean proof. Without --tree, generate one leaf for #eval. With --tree,
split rejected rectangles and emit kernel proofs. Omit the endpoints to
cover all three rectangles in DirectCertCover.lean. The default budgets
are for small trials. No Lean output is created if search falls short.

Use --checkpoint FILE to record each completed trial. Repeat the command
with the same FILE to resume, increasing --work or --budget as needed.
Both limits count cached trials too. --paper-tree skips the paper's
internal rectangles and uses its smaller grids, subdividing further if
the Python bounds reject a paper leaf.

--paper-tree --tree --count reports grid sizes without computing witnesses.
--import-checkpoint OLD --checkpoint NEW copies the verified 153-leaf prefix
from the previous generator and exits. Resume with --checkpoint NEW alone.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from time import perf_counter

from fixed_cert import Bin, HALF, MARGIN, Node, ONE, PAD, Prices, Q, Reject, S, ceil, exponent, parse

CP = parse("0.72263539")


def initial(l, a):
    return ((Q(l)*a).ex()-S)/Q(l)


def penalty(l, a):
    return (5*S*Q(l.hi-l.lo)**2 + 7*S*Q(a.hi-a.lo)**2)/8


def pair(top, bot, cap, node):
    if node.r >= HALF:
        return Q(0)
    s = Q(max(0, HALF-node.h))
    t = Q(max(0, HALF-top.a))
    w = (S-Q(top.a)**2)/2*s + t*t/4
    return Q(bot.l)/240 + max(0, cap.hi-node.x)*w


def rank_weights(l, m, ranks):
    """The two probes at each midpoint share an exponential, independent of cutoff."""
    step = S//(2*m)
    times = range(step, S, 2*step)
    for j in range(ranks+1):
        rho = (j*S)*(Q(l)/ranks)
        extra = (Q(CP)*(S-(-rho).ex())).lo
        weights = []
        for t in times:
            # Lower endpoint of (-rho*(S-t)).ex(), using S-t >= 0.
            wt = exponent((-rho.hi*(S-t))//S)[0]
            weights.extend((max(0, wt*t//S), max(0, wt*(S-t)//S)))
        yield extra, weights


def ordered_prices(l, a, m):
    prices = Prices(l, a)
    step = S//(2*m)
    tags = []
    for i in range(m):
        t = (2*i+1)*step
        tags.extend(((prices.u(t).lo, 2*i), (prices.v(t).lo, 2*i+1)))
    return sorted(tags, reverse=True)


def sweep_row(tags, weights, extra, edges, m):
    """Values in descending edge order. Each positive price enters once."""
    index = total = mass = 0
    scale = S*m
    row = []
    for x in reversed(edges):
        while index < len(tags) and tags[index][0] > x:
            y, i = tags[index]
            w = weights[i]
            total += w*y
            mass += w
            index += 1
        # Sum exact nonnegative products before rounding. This is at least
        # the previous sum of separately rounded products divided by m.
        row.append((total-mass*x)//scale + extra*x//S)
    return row


def corner_keys(l, a, n, bins, m, ranks):
    for r in (l.lo, l.hi):
        for b in (a.lo, a.hi):
            yield r, b, n, m, ranks


@dataclass
class Counts:
    bins: int = 0
    debit: int = 0
    sweeps: int = 0
    edges: int = 0
    probes: int = 0
    rates: int = 0
    weights: int = 0

    def trial(self, n, bins, ranks):
        self.bins += n*bins
        self.debit += 4*(n+1)*(ranks+1)

    def corner(self, n, ranks, probes):
        self.sweeps += 1
        self.edges += (n+1)*(ranks+1)
        self.probes += probes*(ranks+1)

    def rate(self, m, ranks):
        self.rates += 1
        self.weights += m*(ranks+1)

    def summary(self):
        return " ".join(f"{k}={v}" for k, v in vars(self).items())


class Sweep:
    """Reuse only entries needed later on the paper tree. Bound cached integer counts."""
    def __init__(self, plan=()):
        self.remaining = Counter()
        for trial in plan:
            for key in corner_keys(*trial):
                self.remaining[key] += 1
                self.remaining[key[0], key[3], key[4]] += 1
        self.tables = {}
        self.size = 0
        self.counts = Counts()

    def remember(self, key, values, size):
        if self.remaining[key] > 1 and self.size + size <= 1_600_000:
            self.tables[key] = values, size
            self.size += size

    def release(self, *trial):
        for corner in corner_keys(*trial):
            for key in (corner, (corner[0], *corner[3:])):
                if self.remaining[key]:
                    self.remaining[key] -= 1
                    if not self.remaining[key] and key in self.tables:
                        self.size -= self.tables.pop(key)[1]

    def rows(self, l, a, edges, m, ranks):
        n = len(edges)-1
        key = l, a, n, m, ranks
        if key in self.tables:
            return self.tables[key][0]
        rate = l, m, ranks
        if rate in self.tables:
            weights = self.tables[rate][0]
        else:
            weights = list(rank_weights(*rate))
            self.counts.rate(m, ranks)
            self.remember(rate, weights, (2*m+1)*(ranks+1))
        tags = ordered_prices(l, a, m)
        self.counts.corner(n, ranks, sum(y > 0 for y, _ in tags))
        rows = [sweep_row(tags, w, extra, edges, m) for extra, w in weights]
        self.remember(key, rows, (n+1)*(ranks+1))
        return rows


@dataclass
class Witness:
    l: Q
    a: Q
    times: int
    ranks: int
    width: int
    nodes: list
    losses: list
    bins: list
    q: int

    @property
    def margin(self):
        return self.q - penalty(self.l, self.a).hi

    def expression(self):
        box = "⟨"+",".join(q.lean() for q in (self.l, self.a, Q(0)))+"⟩"
        rows = ",\n  ".join(f"⟨{n.lean()},{d}⟩" for n, d in zip(self.nodes, self.losses))
        bins = ",\n  ".join(b.lean() for b in self.bins)
        return f"""⟨{box},⟨#[
  {rows}],{self.width}⟩,[
  {bins}],⟨{self.times},{self.ranks}⟩,{self.q}⟩"""


class Leaf(Witness):
    def __init__(self, l, a, n, bins, times, ranks, sweep=None):
        if not (0 < l.lo <= l.hi <= parse("0.65") and 0 < a.lo <= a.hi < S):
            raise Reject("parameters outside the allowed domain")
        if min(n, bins, times, ranks) <= 0 or S % (2*times):
            raise Reject("need positive counts and exactly representable time midpoints")
        self.l, self.a = l, a
        self.sweep = sweep or Sweep()
        self.sweep.counts.trial(n, bins, ranks)
        self.times, self.ranks = times, ranks
        self.width = ceil(S, n)
        self.edges = [i*S//n for i in range(n+1)]
        self.nodes = []
        self.losses = [0]*n
        self.bins = []
        self.top = top = Prices(l.lo, a.lo)
        self.bot = bot = Prices(l.hi, a.hi)
        U = Q(initial(l.lo, a.lo).lo, initial(l.hi, a.hi).hi)
        floor = (parse("0.72")*(-l).ex()).high(U)
        self.cap = (parse("0.723")-parse("0.277")*floor)/(S-parse("0.723")*(S-(-l).ex()))
        self.G = Q(S, max(S, (S+l*self.cap).hi))
        self.terms = []
        for x, y in zip(self.edges, self.edges[1:]):
            r = top.duration(x)[0]
            h = max(r, top.duration(x, True)[0])
            node = Node(x, y, r, h, 0, 0, *bot.duration(y), *bot.duration(y, True))
            self.nodes.append(node)
            self.terms.append((*node.coeff(top, bot), pair(top, bot, self.cap, node)))
        for i in range(bins):
            self.charge(Q(i*l.hi//bins, (i+1)*l.hi//bins))
        self.debit = [max(u, v) for u, v in zip([0]+self.losses, self.losses+[0])][::-1]
        self.bounds = [self.corner(r, b) for r in (l.lo, l.hi) for b in (a.lo, a.hi)]
        self.q = min(self.bounds)
        if self.margin <= MARGIN:
            raise Reject(f"lower bound {self.margin/S:.12g} does not exceed 1e-6")

    def charge(self, k):
        a, l, H = self.a, self.l, self.cap
        T = l.ex()-S
        R = ONE/a
        above = (R+T)*T
        below = l.ex()*(l*(R-S)+T)
        if a.lo >= HALF:
            N = above
        elif a.hi < HALF:
            N = below
        else:
            N = Q(min(above.lo, below.lo), max(above.hi, below.hi))
        P = T/(S-a)
        K = k.ex()-S
        Z = K*(ONE/(S-a)).low(R+K)
        D = (S+P/2+(P-Z)*H).high(S+T/2+(a/2)*N+(N-Z)*H)
        # Select the tangent near the center of the bin.
        center = Q((k.lo+k.hi)//2).ex()-S
        sigma = center*(R+center).low(ONE/(S-a))
        base = (S+P/2+P*H).high(S+T/2+(a/2+H)*N)
        target = parse("0.27")
        denom = max(S, (base-sigma*(H-target).clip()).hi)
        w = Q(min(parse("0.45"), (a.lo//2+target)*S//denom))
        slope = w*(2*S)-w*w*Z
        if slope.lo < 0:
            raise Reject("negative tangent slope")
        off = (w*a-w*w*D)/self.G
        lower = (a/(S+(S-a)*K)).lo
        varlo = min(t*(S-t)//S for t in (lower, a.hi))
        avg = (Q(k.lo).ex()-S)/Q(k.lo) if k.lo > 0 else ONE
        weight = (Q(Q(-l.hi).ex().lo)*varlo*(avg.lo*k.ex())/2).lo
        p = S-Q(-k.hi).ex().lo
        theta, err = HALF+k/12, S-(k-l).ex()
        if min(p, weight) < 0 or p == 0:
            raise Reject("invalid bin weight")
        self.bins.append(Bin(k, w.lo))
        for i, (prof, neg, late, pen) in enumerate(self.terms):
            line = (weight*(slope*self.edges[i]+off)).lo
            fee = (theta*prof-neg+err*late+pen).hi
            self.losses[i] = max(self.losses[i], ceil(p*max(0, fee-line), S))

    def corner(self, l, a):
        prices = Prices(l, a)
        m, n = self.times, self.ranks
        cp = Q(CP)
        rows = self.sweep.rows(l, a, self.edges, m, n)
        scores = [min(v-d for v, d in zip(row, self.debit)) for row in rows]
        trap = Q(sum(scores[:-1])+sum(scores[1:]))/2/n
        error = Q(6*S)/(24*m*m) + (7*S*Q(self.width)**2)/8
        rank_error = Q(l)**2/(144*n*n)
        base = (S-cp)*initial(l, a)+prices.u(S)-cp
        return (base+l*(trap-error-rank_error)).lo

    def lean(self):
        return f"""import ProphetSecretary.Proofs.Fixed.DirectCert
open Sharp.Fixed.Cert.Direct
set_option maxRecDepth 8192
def sample : Leaf := {self.expression()}
#eval sample.check
"""


ROOTS = [tuple(map(parse, box)) for box in (
    ("0.04", "0.455", "0.1", "0.565"),
    ("0.04", "0.455", "0.64", "0.9"),
    ("0.455", "0.65", "0.1", "0.9"),
)]

# Subdivisions for the three ranges in Appendix D, in preorder.
# A 1 splits the box. A 0 checks a leaf. The three trees have
# 52, 66 and 255 leaves, respectively.
PAPER_TREE = (
    "1110010101001110100110010100111001010100111010011001010011100101001110011001010011010011"
    "010011001100100",
    "1111100100111001100100110010011100011000111111100100100111100011000110010011001001111110"
    "0011000110001111000100100110010011100011000",
    "1111001100100111010100110100110010011110010011010011001100100111010011010011001001111001"
    "0011001001110010100110100110100110010011111111001001101001010011100100111001001100100111"
    "1110010011010010100111001001100100111111001001110010010011001001111100010011000110001110"
    "0100110010011111001001100011001001111000100110001111100101001110010011001001111001001101"
    "0010011100100110010011111001001100011001001110010011001001111111110001001001100011001001"
    "110010010011100010011111001001001100011001001111100100100110001100100",
)


def midpoint(q):
    step = PAD if q.lo % PAD == q.hi % PAD == 0 else 1
    m = (q.lo + q.hi) // (2*step) * step
    if not q.lo < m < q.hi:
        raise Reject("no interior midpoint on the parameter grid")
    return m


def divide(l, a):
    if 2*(l.hi-l.lo) > 3*(a.hi-a.lo):
        m = midpoint(l)
        return "rate", m, (Q(l.lo, m), a), (Q(m, l.hi), a)
    m = midpoint(a)
    return "cutoff", m, (l, Q(a.lo, m)), (l, Q(m, a.hi))


def paper_splits():
    splits = set()
    def decode(l, a):
        if next(bits) == "1":
            splits.add((l, a))
            _, _, left, right = divide(l, a)
            decode(*left)
            decode(*right)
    for (l, L, a, A), code in zip(ROOTS, PAPER_TREE, strict=True):
        bits = iter(code)
        decode(Q(l, L), Q(a, A))
        assert next(bits, None) is None
    return splits


def grid(args, depth):
    d = max(0, depth-6) if getattr(args, "paper_tree", False) else depth
    level = min(5, (d+1)//2)
    times = args.times or (50 if d == 0 else 200 if level >= 2 else 100)
    ranks = args.ranks or (24 if d == 0 else 64 if level >= 2 else 32)
    return args.n << level, args.bins << level, times, ranks


def paper_plan(args, splits):
    """Expected trials before any extra subdivisions required by Python."""
    def visit(l, a, depth):
        if (l, a) in splits:
            _, _, left, right = divide(l, a)
            yield from visit(*left, depth+1)
            yield from visit(*right, depth+1)
        else:
            yield l, a, *grid(args, depth)
    for l, L, a, A in ROOTS:
        yield from visit(Q(l, L), Q(a, A), 0)


def work_limit(n, bins, times, ranks):
    # Charge all grid tests and up to two probes per midpoint, independent
    # of cache hits. Work budgets therefore remain cumulative across restarts.
    return n*bins + 4*(n+1+2*times)*(ranks+1)


def report_plan(plan):
    counts = Counts()
    corners = set()
    rates = set()
    cells = work = old = 0
    for trial in plan:
        _, _, n, bins, m, ranks = trial
        cells += n
        work += work_limit(n, bins, m, ranks)
        old += n*bins + 4*(n+1)*(ranks+1)*m
        counts.trial(n, bins, ranks)
        corners.update(corner_keys(*trial))
    for l, a, n, m, ranks in corners:
        counts.corner(n, ranks, 2*m)
        rates.add((l, m, ranks))
    for _, m, ranks in rates:
        counts.rate(m, ranks)
    print(f"leaves={len(plan)} cells={cells} work={work} old_work={old}",
          counts.summary().replace("probes=", "probes_max="))


class CheckpointError(Exception):
    """A bad checkpoint must stop the run, never trigger another split."""


def checkpoint_header(args):
    header = {k: getattr(args, k) for k in
              ("box", "n", "bins", "times", "ranks", "split", "paper_tree")}
    for name in ("direct_cert.py", "fixed_cert.py"):
        header[name] = sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
    return header


def encode_record(record):
    data = json.dumps(record, separators=(",", ":")).encode()
    return sha256(data).hexdigest().encode() + b" " + data + b"\n"


def decode_record(line):
    digest, _, data = line[:-1].partition(b" ")
    if sha256(data).hexdigest().encode() != digest:
        raise CheckpointError("checkpoint checksum mismatch")
    return json.loads(data)


def import_prefix(args, plan):
    """Only import the known accepted prefix. The new sums dominate its old bounds."""
    raw = args.import_checkpoint.read_bytes()
    if sha256(raw).hexdigest() != "39eb89346f53140378260b5da814a19bc945d0ff6bef56766fb6d618545f19fb":
        raise CheckpointError("expected the original 153-leaf direct.checkpoint")
    header = checkpoint_header(args)
    old = dict(header)
    old["direct_cert.py"] = "7bee83833295bc74c6a35e99cb21cad8ec674c386d2f4d3ca87641f0e9c3fba5"
    original, _, records = raw.partition(b"\n")
    if decode_record(original+b"\n") != old:
        raise CheckpointError("old generator, fixed_cert.py or search settings mismatch")
    lines = records.splitlines(keepends=True)
    for line, (l, a, *g) in zip(lines, plan[:153], strict=True):
        key, result = decode_record(line)
        if key != [l.lo, l.hi, a.lo, a.hi, *g] or isinstance(result, str):
            raise CheckpointError("expected the accepted prefix of the paper tree")
    # Exclusive creation after all validation. The input is never opened for writing.
    try:
        with args.checkpoint.open("xb") as stream:
            stream.write(encode_record(header))
            stream.write(records)
            stream.flush()
            os.fsync(stream)
    except FileExistsError:
        raise CheckpointError("import requires a new --checkpoint file") from None
    print(f"imported={len(lines)} checkpoint={args.checkpoint}")
    print("remaining paper plan", end=" ")
    report_plan(plan[len(lines):])


class Checkpoint:
    """Append checksummed records. A final unterminated record was never committed."""
    def __init__(self, stream, args):
        import fcntl
        self.stream = stream
        self.reused = 0
        try:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise CheckpointError("checkpoint already in use") from None
        stream.seek(0)
        header = checkpoint_header(args)
        if stream.peek(1):
            if self.read(header=True) != header:
                raise CheckpointError("checkpoint mismatch: generator or search settings changed")
        else:
            self.save(header)

    def read(self, header=False):
        while line := self.stream.readline():
            if not line.endswith(b"\n"):
                if header:
                    raise CheckpointError("missing or incomplete checkpoint header")
                # Preserve the torn bytes and mark them incomplete on disk.
                self.stream.write(b"!\n")
                return None
            if not header and line.endswith(b"!\n"):
                continue
            return decode_record(line)

    def save(self, record):
        self.stream.write(encode_record(record))
        self.stream.flush()
        os.fsync(self.stream)

    def trial(self, l, a, n, bins, times, ranks, sweep=None):
        key = [l.lo, l.hi, a.lo, a.hi, n, bins, times, ranks]
        record = self.read()
        if record is not None:
            if record[0] != key:
                raise CheckpointError("checkpoint traversal mismatch")
            self.reused += 1
            result = record[1]
            if isinstance(result, str):
                raise Reject(result)
            nodes, losses, tangents, q = result
            return Witness(l, a, times, ranks, ceil(S, n),
                           [Node(*row) for row in nodes], losses,
                           [Bin(Q(x, y), w) for x, y, w in tangents], q)
        try:
            w = Leaf(l, a, n, bins, times, ranks, sweep)
        except Reject as err:
            self.save([key, str(err)])
            raise
        self.save([key, [w.nodes, w.losses, [[b.k.lo, b.k.hi, b.w] for b in w.bins], w.q]])
        # Drop transient interval tables between trials, just as on resume.
        return Witness(l, a, times, ranks, w.width, w.nodes, w.losses, w.bins, w.q)


class Tree:
    """Track the cost of all attempts, including rejected witnesses."""
    def __init__(self, args, checkpoint=None):
        self.args = args
        self.checkpoint = checkpoint
        self.splits = paper_splits() if getattr(args, "paper_tree", False) else set()
        plan = paper_plan(args, self.splits) if self.splits and not args.split else ()
        self.sweep = Sweep(plan)
        self.attempts = self.work = 0
        self.leaves = []
        self.joins = []
        boxes = [args.box] if args.box else ROOTS
        self.roots = [self.visit(Q(l, L), Q(a, A), 0) for l, L, a, A in boxes]

    def visit(self, l, a, depth):
        if self.attempts >= self.args.budget:
            raise Reject(f"stopped at the {self.args.budget} rectangle budget")
        self.attempts += 1
        if depth >= self.args.split and (l, a) not in self.splits:
            dims = grid(self.args, depth)
            self.work += work_limit(*dims)
            if self.work > self.args.work:
                raise Reject(f"work budget exceeded at rectangle {self.attempts}, depth {depth}")
            try:
                trial = self.checkpoint.trial if self.checkpoint else Leaf
                w = trial(l, a, *dims, self.sweep)
            except Reject as err:
                if depth >= self.args.limit:
                    raise Reject(f"{l}, {a} at depth {depth}: {err}") from err
            else:
                ident = f"L{len(self.leaves)}"
                self.leaves.append((ident, w))
                return ident
            finally:
                self.sweep.release(l, a, *dims)

        if depth >= self.args.limit:
            raise Reject(f"paper tree exceeds depth limit {self.args.limit}")
        axis, m, child1, child2 = divide(l, a)
        left = self.visit(*child1, depth+1)
        right = self.visit(*child2, depth+1)
        ident = f"J{len(self.joins)}"
        self.joins.append((ident, l, a, axis, m, left, right))
        return ident

    @staticmethod
    def header(imports=()):
        return ("module\n\npublic import ProphetSecretary.Proofs.Fixed.DirectCertAssembly\n"
                + "".join(f"public import {name}\n" for name in imports)
                + "\npublic section\nopen Sharp.Fixed.Cert.Direct\n"
                "namespace DirectWitness\n"
                "set_option maxHeartbeats 6000000\n"
                "set_option maxRecDepth 32768\n")

    @staticmethod
    def leaf(ident, w):
        return (f"private def data{ident} : Leaf := {w.expression()}\n"
                f"private theorem pass{ident} : data{ident}.check = true := by decide +kernel\n"
                f"theorem ok{ident} : Covered {w.l.lean()} {w.a.lean()} :=\n"
                f"  exact_leaf (d:=data{ident}) pass{ident}\n")

    def assembly(self):
        for ident, l, a, axis, m, left, right in self.joins:
            yield (f"theorem ok{ident} : Covered {l.lean()} {a.lean()} :=\n"
                   f"  join_{axis} (l:={l.lean()}) (a:={a.lean()}) (m:={m})"
                   f" ok{left} ok{right}\n")
        if not self.args.box:
            proofs = " ".join(f"ok{ident}" for ident in self.roots)
            yield (f"theorem numerical : ∃ t, verify t = true := assemble {proofs}\n"
                   "theorem direct : Sharp.Fixed.Discrete.DirectCheck := of_witness numerical\n"
                   "#print axioms direct\n")
        else:
            l, L, a, A = self.args.box
            yield (f"theorem covered : Covered {Q(l,L).lean()} {Q(a,A).lean()} :="
                   f" ok{self.roots[0]}\n#print axioms covered\n")
        yield "end DirectWitness\n"

    def write(self, out, modules):
        if modules:
            prefix = ".".join(out.absolute().relative_to(Path.cwd()).parts)
            out.mkdir(parents=True, exist_ok=True)
            names = [f"Direct{ident}" for ident, _ in self.leaves]
            for name in names + ["DirectJoin"]:
                if (out / f"{name}.lean").exists():
                    raise Reject(f"{name}.lean already exists in {out}")
            for (ident, w), name in zip(self.leaves, names):
                with (out / f"{name}.lean").open("x") as stream:
                    stream.write(self.header())
                    stream.write(self.leaf(ident, w))
                    stream.write("end DirectWitness\n")
            with (out / "DirectJoin.lean").open("x") as stream:
                stream.write(self.header(f"{prefix}.{name}" for name in names))
                stream.writelines(self.assembly())
        else:
            out.write(self.header())
            for ident, w in self.leaves:
                out.write(self.leaf(ident, w))
            out.writelines(self.assembly())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("box", type=parse, nargs="*", metavar="endpoint",
                        help="lower rate, upper rate, lower cutoff, upper cutoff")
    parser.add_argument("-n", type=int, default=64, help="mark cells")
    parser.add_argument("--bins", type=int, default=12)
    parser.add_argument("--times", type=int, help="override time subdivisions")
    parser.add_argument("--ranks", type=int, help="override rank subdivisions")
    parser.add_argument("--tree", action="store_true", help="split rejected rectangles and generate proofs")
    parser.add_argument("--checkpoint", type=Path, help="save or resume tree trials in this file")
    parser.add_argument("--import-checkpoint", type=Path,
                        help="copy the verified original prefix into a new --checkpoint and exit")
    parser.add_argument("--count", action="store_true", help="count paper-tree work and exit")
    parser.add_argument("--paper-tree", action="store_true", help="use the paper's splits and depth offset")
    parser.add_argument("--modules", action="store_true", help="write separate Lean modules under --out")
    parser.add_argument("--limit", type=int, default=22, help="maximum subdivision depth")
    parser.add_argument("--split", type=int, default=0, help="minimum subdivision depth")
    parser.add_argument("--budget", type=int, default=4, help="maximum number of tree rectangles attempted")
    parser.add_argument("--work", type=int, default=6000000,
                        help="cumulative limit on bin tests, edge visits and probe updates before reuse")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--out", type=Path, help="write Lean sample to a new file")
    output.add_argument("--emit", action="store_true", help="print Lean input")
    args = parser.parse_args()
    if args.checkpoint and not args.tree:
        parser.error("--checkpoint requires --tree")
    if args.paper_tree and (not args.tree or args.box):
        parser.error("--paper-tree requires --tree with no endpoints")
    if args.count or args.import_checkpoint:
        if not args.paper_tree or args.split or args.out or args.emit:
            parser.error("count and import require --tree --paper-tree without --split or Lean output")
        if args.count and (args.import_checkpoint or args.checkpoint):
            parser.error("--count estimates the full plan without a checkpoint")
        if args.import_checkpoint and not args.checkpoint:
            parser.error("--import-checkpoint requires a new --checkpoint")
    if len(args.box) != 4 and (args.box or not args.tree):
        parser.error("provide four endpoints, or omit all four with --tree")
    if args.box:
        l, L, a, A = args.box
        if not (0 < l <= L <= parse("0.65") and 0 < a <= A < S):
            parser.error("parameters outside the allowed domain")
    if any(v is not None and v <= 0 for v in (args.n, args.bins, args.times, args.ranks)):
        parser.error("all grid counts must be positive")
    if args.times and S % (2*args.times):
        parser.error("the time midpoints must be exactly representable")
    if not 0 <= args.split <= args.limit or min(args.budget, args.work) < 1:
        parser.error("require 0 <= split <= limit and positive budgets")
    if args.modules:
        if not (args.out and args.tree):
            parser.error("--modules requires --tree and --out")
        path = args.out.absolute()
        if not path.is_relative_to(Path.cwd()/"ProphetSecretary") or not all(
                p.isascii() and p.isidentifier() for p in path.relative_to(Path.cwd()).parts):
            parser.error("use a project module directory under ProphetSecretary")
    start = perf_counter()
    try:
        if args.count or args.import_checkpoint:
            plan = list(paper_plan(args, paper_splits()))
            if args.count:
                report_plan(plan)
            else:
                import_prefix(args, plan)
            return
        if args.tree:
            if args.checkpoint:
                with args.checkpoint.open("a+b") as stream:
                    tree = Tree(args, Checkpoint(stream, args))
            else:
                tree = Tree(args)
            if args.modules:
                tree.write(args.out, True)
            elif args.out:
                with args.out.open("x") as out:
                    tree.write(out, False)
            elif args.emit:
                tree.write(sys.stdout, False)
            cells = sum(len(w.nodes) for _, w in tree.leaves)
            margin = min(w.margin for _, w in tree.leaves)
            print(f"rectangles={tree.attempts} leaves={len(tree.leaves)} cells={cells}"
                  f" work={tree.work} reused={tree.checkpoint.reused if tree.checkpoint else 0}"
                  f" {tree.sweep.counts.summary()} margin={margin/S:.12g}"
                  f" seconds={perf_counter()-start:.3f}",
                  file=sys.stderr if args.emit else sys.stdout)
            return
        witness = Leaf(Q(l, L), Q(a, A), args.n, args.bins, args.times or 50, args.ranks or 24)
    except (Reject, CheckpointError) as e:
        print("No witness:", e, file=sys.stderr)
        raise SystemExit(1) from e
    source = witness.lean()
    print(f"cells={args.n} bins={args.bins} margin={witness.margin/S:.12g}"
          f" {witness.sweep.counts.summary()} bytes={len(source.encode())}"
          f" seconds={perf_counter()-start:.3f}",
          file=sys.stderr if args.emit else sys.stdout)
    if args.out:
        with args.out.open("x") as stream:
            stream.write(source)
    if args.emit:
        print(source, end="")


if __name__ == "__main__":
    main()
