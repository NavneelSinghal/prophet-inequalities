"""Extract the weight and prefix data for the window profiles after six rounds."""
from collections import deque
from functools import lru_cache
import subprocess
from typing import NamedTuple

from window_checks.window_coarse import S, profiles
from window_checks.window_fine import M, fine, up
from window_work import change, compile_cpp, source

K = 22


class Weights(NamedTuple):
    W: tuple
    ratio: tuple
    omega: tuple
    D: tuple
    sig: tuple
    PR: tuple
    base: int
    prefix: int
    chi: tuple
    prefix_bracket: tuple


@lru_cache(maxsize=2)
def binary(base):
    code = source("verify.cpp")
    start = code.index("struct Profile{")
    bounds = code.index("struct Bounds{")
    build = code.index(" void build(Profile")
    cost = code.index("  array<Z,M+1> cost{};")
    end = code.index("struct Mom{")
    code = (code[:start] + code[bounds:build] + """
 void build(Z qstar){
  int chiLeft=0,chiRight=0,preLeft=0,preRight=0;
  for(auto &v:L)assert(cin>>v);
  for(auto &v:U)assert(cin>>v);
""" + code[cost:end])
    code = change(code, "   assert(0<y0&&y0<=y1&&y1<M);", """
   assert(0<y0&&y0<=y1&&y1<M);
   chiLeft=y0;chiRight=y1;""")
    code = change(code, "    assert(y&&u<M);", """
    assert(y&&u<M);
    preLeft=y;preRight=u;""")
    code = change(code, "    prefix=up(qstar,J[u])-fl(val,M);\n  }", r"""
    prefix=up(qstar,J[u])-fl(val,M);
  }
  assert(J[M]<=3*S);
  auto dump=[](const auto &row){
    for(auto x:row)cout<<x<<' ';
    cout<<'\n';
  };
  dump(W);dump(kernel);
  for(int j=0;j<M;j++)cout<<B[j+1]-B[j]<<' ';
  cout<<'\n';
  dump(D);dump(sig);dump(PR);
  cout<<base<<' '<<prefix<<' '<<chiLeft<<' '<<chiRight
      <<' '<<preLeft<<' '<<preRight<<'\n';""")
    code += """
int main(){
  Z star;
  assert(cin>>star);
  Bounds b;
  b.build(star);
}
"""
    return compile_cpp(code, "window_weights", base)


def verify_arrays(w, L, U, g):
    """Recheck the weight caps, moving minimum and prefix recurrences."""
    assert len(w.W) == len(w.D) == len(w.sig) == len(w.PR) == M+1
    assert len(w.ratio) == len(w.omega) == M
    assert w.D[0] == w.sig[0] == w.PR[0] == 0
    assert w.W[M] == w.W[M-1]
    candidates = deque()
    for i, (ratio, omega) in enumerate(zip(w.ratio, w.omega)):
        assert 0 <= ratio <= S
        prod = L[i+1]*U[i+1]
        assert 0 <= w.W[i]*S*S <= (S-ratio)*prod
        assert w.W[i] == (S-ratio)*(prod//S)//S
        assert w.D[i+1] == w.D[i]+w.W[i]
        assert w.sig[i+1] == w.sig[i]+w.D[i]+w.D[i+1]
        assert w.PR[i+1] == w.PR[i]+L[i]+L[i+1]
        low = i*(S-g)//S
        while candidates and candidates[0][0] < low:
            candidates.popleft()
        bound = i*w.W[i]//M
        while candidates and bound <= candidates[-1][1]:
            candidates.pop()
        candidates.append((i, bound))
        assert 0 <= omega == candidates[0][1]


def verify_star(w, L, U, star):
    if not star:
        assert w.chi == w.prefix_bracket == (0, 0)
        assert not any(w.ratio) and w.prefix == 0
        return
    y0, y1 = w.chi
    y, u = w.prefix_bracket
    assert 0 < y0 <= y1 < M and 0 < y < u < M
    assert not any(w.ratio[y0:])
    su = [0]
    for i in range(y0):
        su.append(su[-1]+U[i]+U[i+1])
    inv = [S-up(su[y0]-su[i], 2*M) for i in range(y0)]
    assert min(inv) > 0
    assert up(sum(up(S*S, a) for a in inv), M) <= star
    lower = sum(S*S//(S-(w.PR[y1]-w.PR[i])//(2*M)) for i in range(1, y1+1))
    assert lower//M >= star

    def denom(h, j):
        return S-(2*w.PR[h]-w.PR[j]-w.PR[j+1]-up(L[j]-L[j+1], 2))//(4*M)

    top = sum((2 if 0 < i < y else 1)*up(S*S, S-up(w.PR[y]-w.PR[i], 2*M))
              for i in range(y+1))
    assert up(top, 2*M) <= star
    assert sum(S*S//denom(u, j) for j in range(u))//M >= star
    val = sum(((2*w.D[u]-w.D[j]-w.D[j+1])//(2*M))*S//denom(y, j)
              for j in range(y))
    assert w.prefix == up(star*up(w.D[u], M), S) - val//M


@lru_cache(maxsize=4)
def weights(i):
    name, star, _, _ = profiles()[i]
    f = fine(i)
    text = subprocess.check_output(
        [binary(name == "base")],
        input=" ".join(map(str, (star, *f.L, *f.U)))+"\n", text=True)
    rows = [tuple(map(int, line.split())) for line in text.splitlines()]
    W, ratio, omega, D, sig, PR, scalars = rows
    base, prefix, y0, y1, y, u = scalars
    w = Weights(W, ratio, omega, D, sig, PR, base, prefix, (y0, y1), (y, u))
    verify_arrays(w, f.L, f.U, 720000000 if name == "base" else 722635390)
    verify_star(w, f.L, f.U, star)
    return w


def charges(i):
    W = weights(i).W
    rows = []
    for text in profiles()[i][3][2:]:
        q0, q1, *v = map(int, text.split())
        assert len(v) == K+1
        for j in range(K):
            start = j*M//K
            stop = ((j+1)*M-1)//K+1
            v[j+1] = max(v[j+1], v[j]-min(W[start:stop])//K)
            slope = K*(v[j+1]-v[j])
            assert all(W[h]+slope >= 0 for h in range(start, stop))
        rows.append((q0, q1, *v))
    assert len(rows) == int(profiles()[i][3][1])
    return tuple(rows)
