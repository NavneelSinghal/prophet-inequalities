"""Generate the shared cutoff trapezoid path used in CommonCover.lean."""
from functools import lru_cache
from math import factorial
from pathlib import Path
from typing import NamedTuple

S=10**18
G=722635390000000000
def ce(x,y):
    return (x+y-1)//y

class Box(NamedTuple):
    l:int
    u:int
    def __add__(a,b):
        return Box(a.l+b.l,a.u+b.u)
    def __sub__(a,b):
        return Box(max(0,a.l-b.u),max(0,a.u-b.l))
    def __mul__(a,b):
        return Box(a.l*b.l//S,ce(a.u*b.u,S))
    def __truediv__(a,b):
        assert b.l>0
        return Box(a.l*S//b.u,ce(a.u*S,b.l))
    def ex(a):
        return Box(max(S,series(a.l).l),series(a.u).u)
    def em(a):
        return one/a.ex()
    def log1(a):
        v=a/(one+a)
        assert v.u<S
        p=v
        l=u=0
        for k in range(1,49):
            l+=p.l//k
            u+=ce(p.u,k)
            p=p*v
        return Box(l,u+ce(p.u*S,49*(S-v.u)))

def pt(x): return Box(x,x)
one=pt(S)
target=pt(G)
rest=one-target

@lru_cache(None)
def series(x):
    assert 0<=x<=4*S
    d=4*S
    e=0
    for n in range(15):
        e=(e+x**n)*d*(n+1)
    den=d**15*factorial(15)
    u=Box(e*S//den,ce((e+2*x**15)*S,den))
    v=u*u
    return v*v

@lru_cache(None)
def integrand(q):
    r=pt(q)
    return target/(rest*r.ex()+target*(one+r))

class Node(NamedTuple):
    q:int
    t:Box
    def __str__(a):
        return f'⟨{a.q},⟨{a.t.l},{a.t.u}⟩⟩'
    def advance(a,q):
        w=pt(q-a.q)
        d=w*(integrand(q)+integrand(a.q))
        e=ce((w*w*w).u,6)
        return Node(q,a.t+Box(max(0,d.l//2-e),ce(d.u,2)+e))
    @lru_cache(None)
    def endpoint(a):
        x=pt(a.q)
        k=rest+target*(one+x)*x.em()
        assert a.t.u<=S
        A=k*(x*(one-a.t)).em()
        off=(x*(target*x.em()/A)).log1()/x
        assert off.u<=S
        return A,one-off
    def accepts(a,b):
        A,h=a.endpoint()
        _,hh=b.endpoint()
        return b.t.u<=h.l and (hh*A).u<=rest.l

def paths():
    a=Node(0,pt(0))
    def cover(a,r,check):
        b=a.advance(r)
        if not check or a.accepts(b):
            path.append(b)
        else:
            assert r-a.q>10**10
            cover(a,(a.q+r)//2,check)
            cover(path[-1],r,check)
    for k,end in enumerate([10,300,550,4000]):
        path=[a]
        for j in range(a.q//(S//1000)+1,end+1):
            cover(path[-1],j*(S//1000),k%2==1)
        yield path
        a=path[-1]
    A,h=a.endpoint()
    assert (h*A+target*pt(a.q).em()).u<=rest.l

root=Path('ProphetSecretary/Proofs/IID/SharedChecks')
ns='Sharp.IID.Common.FP'
pref='ProphetSecretary.Proofs.IID.SharedChecks.'
header="""module

public import ProphetSecretary.Proofs.IID.CommonCover

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Sharp.IID.Common.FP
"""
def emit(name,text):
    path=root/(name+'.lean')
    if path.exists():
        assert path.read_text()==text
    else:
        with path.open('x') as out:
            out.write(text)
def generate():
    root.mkdir(exist_ok=True,parents=True)
    names=[]
    joins=[]
    def combine(d,rows):
        if len(rows)==1:
            return rows[0]
        mid=len(rows)//2
        a,b,i=combine(d,rows[:mid])
        _,c,j=combine(d,rows[mid:])
        key=f'commonJoin{len(joins)}'
        joins.append(f'theorem {key} : Link {d} {a} {c} := Link.trans {i} {j}')
        return a,c,key
    finals=[]
    for i,path in enumerate(paths()):
        d=['false','true'][i%2]
        print(i,d,len(path)-1,flush=True)
        rows=[]
        for j in range(0,len(path)-1,192):
            src=[header]
            name=f'Part{len(names):03}'
            names.append(name)
            for k in range(j,min(j+192,len(path)-1),24):
                a,*mid,b=path[k:k+25]
                key=f'commonLink{i}_{k}'
                nodes=',\n    '.join(map(str,mid))
                src.append(f'theorem {key} : Link {d} {a} {b} :=\n  checked (s := [\n    {nodes}]) (by decide +kernel)\n')
                rows.append((a,b,key))
            src.append('end '+ns+'\n')
            emit(name,'\n'.join(src))
        finals.append(combine(d,rows)[2])
    src=['module','']+['public import '+pref+x for x in names]
    src+=['','@[expose] public section','set_option maxHeartbeats 800000','namespace '+ns,'']+joins
    src+=['','theorem exterior_verified (I : Ranked) (hi : I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate) :',
          '    0.722635390 ≤ I.ratio := by',
          '  refine solve '+' '.join(finals)+' ?_ ?_ ?_ ?_ (by decide +kernel) I hi',
          '  all_goals norm_num [val,S]','','end '+ns,'']
    emit('All','\n'.join(src))
    return names
