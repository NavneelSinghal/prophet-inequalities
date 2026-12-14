"""Compute the coarse clock and reciprocal-chord bounds."""
from functools import lru_cache
import json

from window_work import jobs, work

S = 10**9
H = 100


@lru_cache(maxsize=1)
def profiles():
    return tuple(jobs())


@lru_cache(maxsize=2)
def initial(base):
    values = tuple(map(int, (work / f"U{int(base)}r6").read_text().split()))
    assert len(values) == H + 1 and min(values) > 0
    return values


def hull(values):
    """Indices on the upper concave envelope of equally spaced values."""
    vertices = []
    for i, v in enumerate(values):
        while len(vertices) >= 2:
            a, b = vertices[-2:]
            if (values[b]-values[a])*(i-b) > (v-values[b])*(b-a):
                break
            vertices.pop()
        vertices.append(i)
    return vertices


def envelope(lower, upper):
    """Apply Profile.envelope(-1,S,true), including both rounding steps.

    All abscissae are multiples of M/H. This cancels in the slope tests,
    interpolation and final area comparison.
    """
    recip = [S*S//x for x in upper]
    vertices = hull(recip)
    for a, b in zip(vertices, vertices[1:]):
        for i in range(a, b):
            d = ((b-i)*recip[a] + (i-a)*recip[b]) // (b-a)
            upper[i] = min(upper[i], (S*S + d - 1)//d)
    # At H, ceil(S² / floor(S² / upper[H])) cannot improve upper[H].
    assert all(x <= y for x, y in zip(lower, upper))
    assert all(x >= y for x, y in zip(upper, upper[1:]))
    assert 2*sum(upper)-upper[0]-upper[-1] > 2*H*S


def witnesses(raw, upper):
    """Find one exact reciprocal chord justifying each rounded bound.

    The difference of reciprocals at a,b is (raw[a]-raw[b]) /
    (raw[a]*raw[b]). Cross multiplication below cancels raw[b].
    """
    vertices = []
    for i, v in enumerate(raw):
        while len(vertices) >= 2:
            a, b = vertices[-2:]
            if (raw[a]-raw[b])*v*(i-b) > (raw[b]-v)*raw[a]*(b-a):
                break
            vertices.pop()
        vertices.append(i)
    pairs = [(i, i) for i in range(H+1)]
    for a, b in zip(vertices, vertices[1:]):
        for i in range(a+1, b):
            if upper[i] < raw[i]:
                pairs[i] = (a, b)
    for i, (a, b) in enumerate(pairs):
        if a == b:
            assert a == i and upper[i] == raw[i]
        else:
            assert a < i < b and upper[i] <= raw[i]
            assert upper[i]*((b-i)*raw[b]+(i-a)*raw[a]) >= (b-a)*raw[a]*raw[b]
    return pairs


def coarse(profile_id):
    """Return lower and upper integer lists and 101 pairs of raw indices."""
    name, _, _, rows = profiles()[profile_id]
    base = name == "base"
    g = 720000000 if base else 722635390
    lower = [g]*(H+1)
    raw = [10*x for x in initial(base)]
    upper = raw.copy()
    envelope(lower, upper)
    count, *path = map(int, rows[0].split())
    assert len(path) == 2*count
    for j, v in zip(path[::2], path[1::2]):
        assert 0 < abs(j) < H and g <= v <= 3*S
        if j > 0:
            lower[j] = max(lower[j], v)
        else:
            raw[-j] = min(raw[-j], v)
            upper[-j] = min(upper[-j], v)
        envelope(lower, upper)
    return lower, upper, witnesses(raw, upper)


def validate():
    from window_checks.window_rounds import rows

    witness, = work.glob("polygon-6-*.json")
    data = json.loads(witness.read_text())
    for name in ("base", "sharp"):
        assert len(data[name]) == 6
        for j, i, *_, v in rows(name, data[name]):
            if (j, i) == (5, H-1):
                assert tuple(v) == initial(name == "base")
                break
        else:
            raise AssertionError(f"missing sixth round for {name}")
    assert len(profiles()) == 150
    chords = 0
    for index in range(len(profiles())):
        lower, upper, pairs = coarse(index)
        assert len(lower) == len(upper) == len(pairs) == H+1
        chords += sum(a != b for a, b in pairs)
    print(f"Checked both six-round tables and {len(profiles())} profiles,"
          f" {chords} nontrivial exact chords out of {(H+1)*len(profiles())} bounds.")
