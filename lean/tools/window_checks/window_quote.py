"""Generate signed price lines and proofs for the window strips.

The common module per global row k is QuoteChecks/Q{k:03}.lean.
common_source(k) returns its source. tables(k).pair(a,e,l,r) uses the C++
half-open time block [a,e), probability indices l,r. pair_source(k, strips)
returns a second module importing the common module, in the same namespace.
Each strip starts with (a,e,l,r). The returned pair contains, in order,
low, left first/last/surcharge, right first/last/surcharge. Lean uses h=e-1.
First and last are lifted trillionths. Low and surcharges are billionths.
"""
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
import re
from typing import NamedTuple

from window_work import nat_vector
from window_checks.window_profile_batch import join
from window_work import work, write

ROOT = Path('ProphetSecretary/Proofs/Windows')
CANDIDATES = [list(map(int,x.split())) for x in Path('inputs/secretary/windows/strip-candidates.txt').read_text().splitlines()]
ROWS = [x[0] for x in CANDIDATES]


def prefix(values):
    return list(accumulate(values, initial=0))


def trapezoids(xs):
    return prefix(x+y for x,y in zip(xs,xs[1:]))


def ceil_div(x, y):
    return -(-x//y)


class Pair(NamedTuple):
    low: int
    q0: int
    z0: int
    feeL: int
    q1: int
    z1: int
    feeR: int


class Tables:
    def __init__(self,W,v,lift):
        assert len(W)==4000 and len(v)==23
        self.W,self.v,self.lift=W,v,lift
        self.D=prefix(W)
        self.sig=trapezoids(self.D)
        self.partialV=trapezoids([x+lift for x in v])
        self.original_partial=trapezoids(v)
        self.small=[]
        for i,w in enumerate(W):
            self.small.append(min(w+22*(v[j+1]-v[j])
                for j in range(i*22//4000,min(21,(i+1)*22//4000)+1)))
        assert min(self.small)>=0 and max(self.small)<2**36
        self.P,self.M,self.N=[],[],[]
        for values,step in [(W,22),([22*(y-x) for x,y in zip(v,v[1:])],4000)]:
            jumps=[x-y for x,y in zip(values,[0]+values)]
            self.P.append(prefix(max(0,d) for d in jumps))
            self.M.append(prefix(max(0,d)*(step*i)**2 for i,d in enumerate(jumps)))
            self.N.append(prefix(min(0,d)*(step*i)**2 for i,d in enumerate(jumps)))

    def price(self,i,j):
        if i==0:return j*self.v[0]//1000
        z=i*(1000-j)
        k,r=divmod(z,1000)
        q=1000*(self.sig[i]-self.sig[k])-r*(2*self.D[k]+ceil_div(r*self.W[k],1000))
        def area(x):
            b,r=divmod(x*22,4000000)
            return self.original_partial[b]*4000000**2+r*((8000000-r)*self.v[b]+r*self.v[b+1])
        return q//(8000000*i)+(area(i*1000)-area(z))*4000//(704000000000000*i)

    def surcharge(self,a,h,j):
        if h<=a+1 or j==0:return 0
        def read(xs,k):
            return xs[0][ceil_div(k,22000)]+xs[1][ceil_div(k,4000000)]
        def positive(xs):
            return read(xs,22000*h)-read(xs,22*a*(1000-j)+1)
        lo=22*h*(1000-j)
        neg=read(self.N,max(lo,22000*a+1))-read(self.N,lo)
        d=max(0,positive(self.M)+neg)
        sq=(h-a)**2//4
        return min(ceil_div(d*sq,3872000*max(1,a)**3),
                   ceil_div(positive(self.P)*j*(2000-j)*sq,8000000000*(h-a)))

    def pair(self,a,e,l,r):
        assert 0<=a<e<=4000 and 0<=l<=r<=1000
        h=e-1
        low=min(10**10,min(self.small[a*(1000-r)//1000:h*(1000-l)//1000+1]))
        def one(j):
            fee=self.surcharge(a,h,j)
            return (1000*(self.price(a,j)-fee)+j*self.lift,
                    1000*(self.price(h,j)-fee)+j*self.lift,fee)
        return Pair(low,*one(l),*one(r))


@lru_cache(maxsize=3)
def tables(row_id):
    """Use exactly the ordinates of the imported Lean input."""
    src=(ROOT / f'MeshChecks/M{ROWS[row_id]:03}.lean').read_text()
    m=re.search(r'def W : ℕ → ℤ := fun i => Int.ofNat \(packed (\d+) #\[(.*?)\] i\)',src,re.S)
    w=int(m[1])
    chunks=list(map(int,m[2].split(',')))
    W=[(chunks[i//64]>>(i%64*w))%2**w for i in range(4000)]
    line=src.split(f'def row{row_id:03} : Input :=')[1].split('#[')[1].split(']')[0]
    return Tables(W,list(map(int,line.split(','))),CANDIDATES[row_id][8])


def signed(xs):
    offset=max(0,-min(xs))
    v=nat_vector([x+offset for x in xs])
    return f'(fun i => Int.ofNat ({v} i) - {offset})' if offset else f'(fun i => Int.ofNat ({v} i))'


def header(k,dependency):
    return f"""module

public import ProphetSecretary.Proofs.Windows.{dependency}
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace Sharp.Windows.Strip.QuoteChecks.Q{k:03}
"""


def span(name,expr,n,block):
    proof=[]
    names=[]
    for i in range(0,n,block):
        part=f'{name}{i:06}'
        proof.append(f'theorem {part} : Span ({expr}) {i} {min(n,i+block)} := Span.prove (by decide +kernel)')
        names.append(part)
    proof.append(f'theorem {name} : Span ({expr}) 0 {n} := {join(names,"Span.join")}')
    return '\n'.join(proof)


def common_source(k,block=125):
    t=tables(k)
    w=nat_vector(t.small,40).split('Nat.shiftRight ',1)[1].split(' (Nat.mul i',1)[0]
    def columns(xs):
        return f'⟨{signed(xs[0])},{signed(xs[1])}⟩'
    budget=f'BudgetChecks.B{ROWS[k]:03}'
    dep=budget if ROWS[k]<4 else f'PackedChecks.Profile{ROWS[k]:03}'
    return header(k,f'StripQuote\npublic import ProphetSecretary.Proofs.Windows.{dep}')+f"""
def input : Input := {budget}.input{k:03}
def areas : Endpoint.Sums := ⟨{signed(t.D)},{signed(t.sig)},{signed(t.partialV)}⟩
def jumps : TimeHinge.Table := ⟨{columns(t.P)},{columns(t.M)},{columns(t.N)}⟩
def book : PriceBook := ⟨areas,jumps,{w}⟩
{span('steps','book.step input',4000,block)}
theorem book_valid : book.Valid input :=
  PriceBook.valid (by decide +kernel) steps (Span.prove (by decide +kernel))
theorem areas_valid : areas.Valid input := book_valid.areas
end Sharp.Windows.Strip.QuoteChecks.Q{k:03}
"""


def pair_source(k,strips,block=100,standalone=False):
    t=tables(k)
    rows=[tuple(x[:4]) for x in strips]
    if not rows: raise ValueError('empty strip list')
    pairs=[t.pair(*row) for row in rows]
    a,e,l,r=map(nat_vector,zip(*rows))
    low,q0,z0,fl,q1,z1,fr=zip(*pairs)
    start=(common_source(k)+f'namespace Sharp.Windows.Strip.QuoteChecks.Q{k:03}\n'
           if standalone else header(k,f'QuoteChecks.Q{k:03}'))
    return start+f"""
def bounds (i : ℕ) := ({a} i,{e} i,{l} i,{r} i)
def pair (i : ℕ) : PricePair :=
  ⟨{nat_vector(low)} i,⟨{signed(q0)} i,{signed(z0)} i,{nat_vector(fl)} i⟩,
    ⟨{signed(q1)} i,{signed(z1)} i,{nat_vector(fr)} i⟩⟩
def priceOK (i : ℕ) :=
  let (a,e,l,r) := bounds i
  (pair i).check input book a (e-1) l r
{span('checked','priceOK',len(rows),block)}
end Sharp.Windows.Strip.QuoteChecks.Q{k:03}
"""
