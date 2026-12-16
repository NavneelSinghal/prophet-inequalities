"""Candidate intervals for the Lean derivative and curvature comparisons."""
import json
from pathlib import Path
from iid_certificates.middle_check import Q,S,zero,one,pt,target,tau,integrate
from typing import NamedTuple
from time import perf_counter

class Jet(NamedTuple):
    v:Q
    d:Q=zero
    dd:Q=zero
    def __neg__(a): return Jet(-a.v,-a.d,-a.dd)
    def __add__(a,b): return Jet(a.v+b.v,a.d+b.d,a.dd+b.dd)
    def __sub__(a,b): return a+-b
    def __mul__(a,b):
        p=a.d*b.d
        return Jet(a.v*b.v,a.d*b.v+a.v*b.d,a.dd*b.v+p+(p+a.v*b.dd))
    def __truediv__(a,b):
        v=a.v/b.v
        d=(a.d-v*b.d)/b.v
        q=d*b.d
        return Jet(v,d,(a.dd-(q+v*b.dd)-q)/b.v)
    def ex(a):
        v=a.v.ex()
        d=v*a.d
        return Jet(v,d,d*a.d+v*a.dd)
    def ln(a):
        d=a.d/a.v
        return Jet(a.v.ln(),d,(a.dd-d*a.d)/a.v)

def evaluate(L,o):
    ss=list(integrate(L,7,4,o))
    assert ss[3][2][2][1].l>tau
    for first,i,(_,b,_) in ss:
        assert b[1].h<S and b[2].l>0 and (first or b[6].h<=S//2)
    y=ss[-1][2][2]
    T,K,Z=(Jet(y[i],y[i+7] if o else zero,y[i+21] if o==2 else zero) for i in [1,2,3])
    l=Jet(L,one)
    u=Jet(one)
    g=Jet(pt(target))
    e=(-l).ex()
    m=(-l*(u-T)).ex()
    h=m+g*l*e/K
    assert h.v.h<S
    return l*(u-g-e*Z)+K*m*h.ln(),ss

def cells(a,b,central):
    # The interiors cover closed rate cells, including shared boundaries.
    pad=S//10**14
    L=Q(a-pad,b+pad)
    mid=(a+b)//2
    try:
        H,s=evaluate(L,2 if central else 1)
        if central:
            if H.dd.l>=799*S//100000:
                yield a,b,L,2,H,s,None
                return
        else:
            if H.v.l*10**8>b:
                yield a,b,L,1,H,s,None
                return
            V,p=evaluate(pt(mid),0)
            if (V.v+Q(a-mid,b-mid)*H.d).l*10**8>b:
                yield a,b,L,1,H,s,(V,p)
                return
    except (ArithmeticError,AssertionError):
        if b-a<=S//10**6: raise
    assert b-a>S//10**6,(a,b,central)
    yield from cells(a,mid,central)
    yield from cells(mid,b,central)

def generate(lo,hi):
    start=perf_counter()
    for i in range(lo,hi,5):
        path=Path(f'.lake/window-work/middle-stage-{i}.json')
        if path.exists(): continue
        data=list(cells(i*(S//1000),(i+5)*(S//1000),405<=i<410))
        with path.open('x') as out:
            json.dump(data,out,separators=(',',':'))
        print(i,len(data),sum(bool(x[-1]) for x in data),round(perf_counter()-start,1),flush=True)
