"""Check the fine grid of integer witnesses for each clock profile."""
from functools import lru_cache
import subprocess
from typing import NamedTuple

from window_checks.window_coarse import S, H, coarse, profiles
from window_envelope import program
from window_work import change, compile_cpp

M = 4000
STEP = M // H
V = 10**13


class Fine(NamedTuple):
    L: tuple
    U: tuple
    early: tuple
    cum: tuple
    witnesses: tuple


@lru_cache(maxsize=2)
def binary(base):
    code = program(5)
    code = change(code, "  P.prepare();", r"""
  P.prepare();
  auto dump=[](const auto &row){
    for(auto x:row) cout<<x<<' ';
    cout<<'\n';
  };
  dump(P.L);dump(P.U);dump(P.cum);dump(early);dump(U);
""")
    code = change(code, "if(l==previous){inherited++;continue;}",
                  'if(l==previous){cout<<"inherited\\n";continue;}')
    # The witness at i is printed as soon as the bisection at i ends.
    code = code[:code.index("   if(P.bad>=0 && (P.clash")] + r"""
   if(P.bad>=0 && (P.clash(j,l,P.bad,P.ca)||P.clash(j,l,P.bad,P.cb))){
     int a=P.clash(j,l,P.bad,P.ca)?P.ca:P.cb;
     // At coincidence i=40*k the other endpoint is unused.
     if(j==P.bad*h)a=0;
     assert(0<=a && a<=H && P.clash(j,l,P.bad,a));
     cout<<"clash "<<P.bad<<' '<<a<<'\n';
   }else{
     if(!P.area(j,l,P.ca,P.cb)){
       cerr<<"missing area witness at "<<j<<'\n';exit(1);
     }
     cout<<"area "<<P.ca<<' '<<P.cb<<'\n';
   }
  }
  dump(L);
 }
};
int main(){
  Profile p;
  p.L.fill(g);
  for(int j=0;j<=H;j++)p.U[j]=10*(baseline?up1[j]:up0[j]);
  assert(p.envelope(-1,S,true));
  Z qstar,lambda;
  int count;
  assert(cin>>qstar>>lambda>>count);
  for(int j=0;j<count;j++){
    int i; Z v;
    assert(cin>>i>>v);
    assert(p.split(i,v));
  }
  Bounds bounds;
  bounds.build(p,qstar,lambda);
}
"""
    return compile_cpp(code, "window_fine", base)


def up(a, b):
    return -((-a)//b)


def mean_upper(u, v):
    z = up(V*(u-v)**2, (u+v)**2)
    assert 0 <= z < V
    h = up(V*V, 11*(V-z))
    for j in range(4, -1, -1):
        h = up(V, 2*j+1) + up(h*z, V)
    return up(2*u*v*h, (u+v)*V)


def verify(data, lower, upper, g, qstar, rate):
    """Recheck the C++ output with the integer tests in StripAreaData."""
    L, U, early, cum, witnesses = data
    assert len(cum) == H+1 and cum[0] == 0
    assert len(L) == len(U) == len(early) == len(witnesses) == M+1
    assert L[M] == g and early[0] == 0
    assert U[::STEP] == tuple(upper)
    for j in range(H):
        assert cum[j+1] == cum[j] + STEP*mean_upper(upper[j], upper[j+1])
        for r in range(STEP):
            assert U[j*STEP+r] == up((STEP-r)*upper[j]+r*upper[j+1], STEP)

    surv = S-g
    for i in range(1, M+1):
        if qstar:
            surv = min(S, surv + up(up(g*(up(S*S, surv)+rate), S), M))
            assert early[i] == g*S//surv
        else:
            assert early[i] == 0
        v = L[i-1]
        assert g <= L[i] <= v <= U[i-1]
        kind, *args = witnesses[i]
        if kind == "inherited":
            prev = max(L[i], early[i])
            if i % STEP == 0:
                prev = max(prev, lower[i//STEP])
            assert not args and v == prev
        elif kind == "clash":
            k, a = args
            assert 0 <= k <= H and 0 <= a <= H
            t, p = STEP*k, STEP*a
            if i == t:
                assert v < lower[k]
            else:
                assert p != i and min(i, p) <= t <= max(i, p)
                assert abs(i-p)*v*upper[a] < lower[k]*(abs(t-i)*v+abs(t-p)*upper[a])
        else:
            assert kind == "area"
            a, b = args
            assert 0 <= a < b <= H and STEP*a <= i <= STEP*b
            total = (cum[a] + (i-STEP*a)*mean_upper(upper[a], v)
                     + (STEP*b-i)*mean_upper(v, upper[b]) + cum[H]-cum[b])
            assert total <= M*S


@lru_cache(maxsize=4)
def fine(profile_id):
    """Get fine-mesh data with one checked witness per reverse step."""
    name, qstar, rate, rows = profiles()[profile_id]
    base = name == "base"
    text = subprocess.check_output(
        [binary(base)], input=f"{qstar} {rate} {rows[0]}\n", text=True)
    lines = text.splitlines()
    assert len(lines) == M+6
    lower, upper, _ = coarse(profile_id)
    assert list(map(int, lines[0].split())) == lower
    assert list(map(int, lines[1].split())) == upper
    cum, early, U, L = (tuple(map(int, lines[i].split())) for i in (2, 3, 4, -1))
    witnesses = [("inherited",)]  # zero is unused
    for line in reversed(lines[5:-1]):
        kind, *args = line.split()
        witnesses.append((kind, *map(int, args)))
    data = Fine(L, U, early, cum, tuple(witnesses))
    verify(data, lower, upper, 720000000 if base else 722635390, qstar, rate)
    return data
