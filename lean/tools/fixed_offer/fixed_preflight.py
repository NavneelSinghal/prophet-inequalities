"""Check the arithmetic of raised-stream witnesses with signed integer intervals."""
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from hashlib import sha256
import re
from time import perf_counter, process_time
from types import SimpleNamespace

from fixed_cert import HALF, MARGIN, ONE, S, Leaf, Prices, Q, Tree, ceil, cost
from fixed_offer.fixed_chunks import GENERATED, parse_leaf


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tree():
    """Reconstruct Tree.check top-down, checking the exact serialized tree too."""
    data = (GENERATED / "RaisedJoin.lean").read_text()
    pattern = (r"def t(J\d+) : Tree := \.(rate|cutoff) (\d+) t([JL]\d+) t([JL]\d+)\n"
               r"theorem ok\1 : t\1.check ⟨(\d+),(\d+)⟩ ⟨(\d+),(\d+)⟩ = true :=")
    joins = {}
    for key, axis, split, left, right, l, L, a, A in re.findall(pattern, data):
        require(key not in joins, f"duplicate tree node {key}")
        joins[key] = (key, Q(int(l), int(L)), Q(int(a), int(A)), axis, int(split), left, right)
    require(len(joins) == 77, "expected 77 joins")
    root = re.search(r"NumericalLeaves := ⟨t(J\d+),ok\1⟩", data).group(1)
    files = [f"RaisedL{i}" for i in range(78)]
    require({p.stem for p in GENERATED.glob("RaisedL*.lean")} == set(files),
            "expected L0 through L77")
    imports = (".".join((*GENERATED.parts, name)) for name in files)
    spec = SimpleNamespace(joins=joins.values(), top=root, full=True)
    require(data == Tree.header(imports) + "".join(Tree.assembly(spec)),
            "unexpected join syntax or proof arguments")
    seen = set()
    leaves = {}

    def visit(key, l, a):
        require(key not in seen, f"reused child {key}")
        seen.add(key)
        if key.startswith("L"):
            leaves[key] = (l, a)
            return
        _, ll, aa, axis, split, left, right = joins[key]
        require((l, a) == (ll, aa), f"rectangle mismatch at {key}")
        q = l if axis == "rate" else a
        require(q.lo < split < q.hi, f"invalid split at {key}")
        lo, hi = Q(q.lo, split), Q(split, q.hi)
        visit(left, *( (lo, a) if axis == "rate" else (l, lo) ))
        visit(right, *( (hi, a) if axis == "rate" else (l, hi) ))

    visit(root, Q(4*10**38, 455*10**37), Q(5*10**39, 64*10**38))
    require(seen == set(joins) | {f"L{i}" for i in range(78)}, "unreachable tree data")
    return leaves


def exp_ok(q):
    return -S <= q.lo <= q.hi <= S


def arg_ok(l, t):
    # Both rounded endpoints of Q.exact(-l) * Q.exact(t) lie in [-S,S].
    return -S*S <= l*t <= S*S


def u_ok(p, s):
    return s == 0 or (s > 0 and p.l > 0 and arg_ok(p.l, s)
                      and arg_ok(p.l, max(s-p.a, 0)))


def v_ok(p, s):
    return s == p.a or (p.l > 0 and arg_ok(p.l, s-p.a))


def below(p, x, r, h):
    return (0 <= r <= h <= S and u_ok(p, r) and v_ok(p, h)
            and p.u(r).hi <= x and p.v(h).hi <= x)


def upper_tests(p, x, r, h):
    return ((r == S or (u_ok(p, r) and x <= p.u(r).lo))
            and (h == S or (v_ok(p, h) and x <= p.v(h).lo)))


def above(p, x, r, h):
    return 0 <= r <= h <= S and upper_tests(p, x, r, h)


def up_ok(p, t):
    return p.l > 0 and arg_ok(p.l, t) and arg_ok(p.l, max(t-p.a, 0))


def pref_ok(p, t):
    return p.l > 0 and arg_ok(p.l, t) and arg_ok(p.l, p.a)


def k_ok(p, n, c, b):
    return all(pref_ok(p, t) for t in (max(n.r-c, 0), max(n.h-c, 0),
                                       max(max(n.r, b)-c, 0), b))


def check_node(n, top, bot, z, q):
    """CertNodes.nodeOK and prepare, including the conditional upper bracket."""
    m = min(n.x, z.lo)
    require(n.x <= n.y and m >= 0 and 0 <= n.r <= n.h <= S
            and n.r <= n.r0 + (n.x-m) and n.h <= max(n.r, n.h0+(n.x-m)), "basic")
    require(below(top, m, n.r0, n.h0), "below")
    h = max(n.ru2, n.hu2)
    require(z.lo < n.y or above(bot, n.y, n.ru2, h), "above")
    require(0 <= n.ru <= n.ru2 <= S and 0 <= n.hu <= n.hu2 <= S
            and u_ok(bot, n.ru) and v_ok(bot, n.hu)
            and bot.u(n.ru).hi <= n.y and bot.v(n.hu).hi <= n.y
            and upper_tests(bot, n.y, n.ru2, n.hu2), "bracket")
    require(up_ok(bot, n.ru) and pref_ok(bot, n.hu) and pref_ok(bot, top.a)
            and up_ok(top, n.r) and k_ok(top, n, 0, bot.a)
            and up_ok(bot, max(n.r-HALF, 0)) and k_ok(bot, n, HALF, top.a), "momentsOK")
    prof, neg, late = n.coeff(top, bot)
    if n.r < HALF:
        prof += Q(bot.l)/120
    c = cost(q, top.a, n.ru2, h)
    return (n.x, n.y, prof, neg.lo, late, max(c.lo, 0) if n.y <= z.lo else 0)


def cap(l, a, z):
    """CertCap.capOK, Box.H, Box.G and the common Lipschitz bound."""
    require(arg_ok(l.lo, a.lo) and arg_ok(l.hi, a.hi) and exp_ok(-l), "cap arguments")

    def point(r, t):
        return ((Q(r)*t).ex()-S)/Q(r)

    u = Q(point(l.lo, a.lo).lo, point(l.hi, a.hi).hi)
    den = S-l*z
    denom = S-723*10**37*(S-(-l).ex())
    require(den.lo > 0 and denom.lo > 0, "cap denominators")
    floor = (72*10**38*(-l).ex()).high(u/den)
    H = (723*10**37-277*10**37*floor)/denom
    base = ONE/den
    G = Q(base.lo, max(base.hi, (S+l*H).hi))
    require(exp_ok(l) and a.lo > 0 and (S-a).lo > 0 and G.lo > 0, "Fit.ok denominators")
    T = l.ex()-S
    L = (S+(HALF+H)*T/(S-a)).high(S+T/2+(a/2+H)*((ONE/a+T)*T))
    return H, G, L


def tangent(l, a, q, caps, b):
    """CertArithmetic.Bin.ok and CertTangent.tangentOK, with signed offset."""
    H, G, L = caps
    k, w = b.k, Q(b.w)
    require(exp_ok(Q(-k.hi)) and exp_ok(k-l), "Bin.ok exponential")
    p = S-Q(-k.hi).ex().lo
    require(p > 0, "Bin.p")
    require(exp_ok(Q(-l.hi)) and exp_ok(k) and exp_ok(Q(k.lo)), "Fit.weightOK exponential")
    T = k.ex()-S
    den = S+(S-a)*T
    require(den.lo > 0, "Fit.weightOK denominator")
    lower = (a/den).lo
    varlo = min(t*(S-t)//S for t in (lower, a.hi))
    avg = (Q(k.lo).ex()-S)/Q(k.lo) if k.lo > 0 else ONE
    weight = (Q(q)*varlo*(avg.lo*k.ex())/2).lo
    require(min(q, varlo, avg.lo, weight) >= 0, "Fit.weightOK signs")
    sig = T*(ONE/(S-a)).low(ONE/a+T)
    excess = (l-k).clip()
    eta = a*(S-excess*excess/12)
    omega = eta*excess
    slope = w*(2*S+omega)-w*w*sig
    require(b.w >= 0 and slope.lo >= 0, "Fit.ok signs")
    offset = (w*a*(S+2*S*omega/3)-w*w*(L-sig*H)+H*excess*(w*eta).low(w*w/a))/G
    return p, weight, slope, offset, HALF+k/12, S-(k-l).ex()


def high_product(a, b):
    """Exactly Q.mul.hi, including mixed signs and the ceiling."""
    return ceil(max(a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi), S)


def sweep(rows, params):
    p, weight, slope, offset, theta, err = params
    end, credit, worst = S, 0, None
    for i in range(len(rows)-1, -1, -1):
        x, y, prof, neg, late, c = rows[i]
        require(y == end and 0 <= x <= y and credit >= 0, "nonconsecutive sweep")
        # Exact low endpoint: x and weight are nonnegative, even if offset.lo < 0.
        score = weight*(slope.lo*x//S + offset.lo)//S
        fee = high_product(theta, prof) - neg + high_product(err, late)
        margin = score + credit - fee
        if margin < MARGIN:
            raise ValueError(f"node {i} score={score} credit={credit} fee={fee} margin={margin}")
        if worst is None or margin < worst[0]:
            worst = (margin, i, x, score, credit, fee)
        credit += (y-x)*min(5*S, c*S//p)//S
        end = x
    require(end == 0, "missing first node")
    return worst


def check_leaf(item):
    key, bounds = item
    start = process_time()
    path = GENERATED / f"Raised{key}.lean"
    leaf = parse_leaf(path)
    leaf.expression = lambda: Leaf.expression(leaf)
    expected = Tree.header() + Tree.leaf(key, leaf) + "end RaisedWitness\n"
    require(path.read_text() == expected, f"{key}: data did not round-trip exactly")
    l, a, z = leaf.l, leaf.a, leaf.z
    require((l, a) == bounds, f"{key}: exact_leaf rectangle mismatch")
    require(0 < l.lo <= l.hi <= 65*10**38 and 0 < a.lo <= a.hi < S, f"{key}: Box.ok")
    top, bot = Prices(l.lo, a.lo), Prices(l.hi, a.hi)
    rl, hl, ru, hu = leaf.root
    require(0 <= z.lo <= z.hi and exp_ok(-l), f"{key}: root arguments")
    q, qhi = (-l).ex().lo, (-l).ex().hi
    require(q >= 0 and above(bot, z.lo, rl, hl) and below(top, z.hi, ru, hu), f"{key}: root")
    root = min(cost(q, a.lo, rl, hl).lo, -cost(qhi, a.hi, ru, hu).hi)
    require(root > 0, f"{key}: root signs")
    caps = cap(l, a, z)
    rows = []
    for i, n in enumerate(leaf.nodes):
        try:
            rows.append(check_node(n, top, bot, z, q))
        except (ValueError, AssertionError) as e:
            raise ValueError(f"{key} node {i}: {e}") from e
    mid = process_time()
    edge, worst = 0, None
    for i, b in enumerate(leaf.bins):
        require(b.k.lo <= edge, f"{key}: gap before bin {i}")
        edge = b.k.hi
        try:
            margin, *rest = sweep(rows, tangent(l, a, q, caps, b))
        except (ValueError, AssertionError) as e:
            raise ValueError(f"{key} bin {i}: {e}") from e
        if worst is None or margin < worst[0]:
            worst = (margin, key, i, *rest)
    require(edge >= l.hi, f"{key}: last bin does not cover rate")
    return (key, len(rows), len(leaf.bins), worst, root, mid-start, process_time()-mid)


def run(jobs, log):
    start = perf_counter()

    def record(line):
        print(line, flush=True)
        if log:
            print(line, file=log, flush=True)

    require(__debug__, "run without -O so fixed_cert.Q checks every ordered interval and divisor")
    require(S == 10**40 and HALF == 5*10**39 and MARGIN == 10**34, "arithmetic constants")
    leaves = tree()
    digest = sha256()
    for path in sorted(GENERATED.glob("Raised*.lean")):
        digest.update(path.read_bytes())
    record(f"Coverage OK: 77 joins, 78 leaves, [0.04,0.455] x [0.5,0.64], jobs={jobs}")
    record(f"SHA256 of concatenated Raised*.lean files in lexical order: {digest.hexdigest()}")
    record(f"Scale={S} required_margin={MARGIN}. All bounds in integer units.")
    items = sorted(leaves.items(), key=lambda t: (GENERATED/f"Raised{t[0]}.lean").stat().st_size,
                   reverse=True)
    results = []
    with ProcessPoolExecutor(jobs) if jobs > 1 else nullcontext() as pool:
        for result in (pool.map(check_leaf, items) if pool else map(check_leaf, items)):
            results.append(result)
            key, n, k, worst, root, t1, t2 = result
            record(f"{key} OK nodes={n} bins={k} min_margin={worst[0]} "
                   f"root_sign_gap={root} CPU_seconds={t1+t2:.3f}")
    nodes, bins, pairs = (sum(r[1] for r in results), sum(r[2] for r in results),
                          sum(r[1]*r[2] for r in results))
    require(nodes == 119808 and bins == 1391, "unexpected total node or bin count")
    margin, key, i, j, x, score, credit, fee = min(r[3] for r in results)
    record(f"PASS leaves={len(results)} nodes={nodes} bins={bins} pairs={pairs} "
           f"minimum_root_sign_gap={min(r[4] for r in results)}")
    record(f"Minimum margin={margin} slack={margin-MARGIN} at {key} bin={i} node={j} "
           f"(zero-based) x={x} score={score} incoming_credit={credit} fee={fee}")
    record(f"Elapsed={perf_counter()-start:.3f}s worker_CPU_load_and_nodes={sum(r[5] for r in results):.3f}s "
           f"worker_CPU_bins_and_sweeps={sum(r[6] for r in results):.3f}s")
