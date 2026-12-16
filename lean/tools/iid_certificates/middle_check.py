"""Candidate intervals for Model.Step.test. All arithmetic is directed.
The Lean proof checks the input state, the box on the entire step, and the
output enclosure using normalized Taylor coefficients and a Lagrange term.
"""
from fractions import Fraction
from functools import lru_cache
from math import factorial
from pathlib import Path
from typing import NamedTuple
import json

S=10**40
def fixed(s):
    v=Fraction(s)*S
    assert v.denominator==1
    return v.numerator

policy = Path(__file__).resolve().parents[2] / 'inputs/secretary/iid/critical_policy.json'
data = json.loads(policy.read_bytes())
target=fixed(data['target'])
delta=fixed(data['delta'])
tau=fixed(data['tau'])
shape=list(map(fixed,data['shape']))
anchor=fixed(data['anchor']['point'])
eta=fixed(data['anchor']['half_width'])

def ce(a,b): return -((-a)//b)

@lru_cache(None)
def expnum(x):
    assert -S<=x<=S
    a=0
    for i in range(37):
        a=(a+x**i)*S*(i+1)
    return S*a

@lru_cache(None)
def lognum(x):
    assert 3*S<=5*x<=5*S
    a=x-S
    d=x+S
    v=0
    for j in range(67):
        v=v*d*(j+1)+(0 if j%2 else 2*a**(j+1)*factorial(j))
    return v*S,d**67*factorial(67)

den=S**37*factorial(37)
class Q(NamedTuple):
    l:int
    h:int
    def __str__(a): return f'⟨{a.l},{a.h}⟩'
    def __add__(a,b): return Q(a.l+b.l,a.h+b.h)
    def __neg__(a): return Q(-a.h,-a.l)
    def __sub__(a,b): return a+-b
    def __mul__(a,b):
        if a==zero or b==zero: return zero
        p=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return Q(min(p)//S,ce(max(p),S))
    def __truediv__(a,b):
        assert b.l>0
        return Q(min(a.l*S//b.l,a.l*S//b.h),max(ce(a.h*S,b.l),ce(a.h*S,b.h)))
    def by(a,n): return Q(a.l//n,ce(a.h,n))
    def ex(a): return Q(expnum(a.l)//den-1,ce(expnum(a.h),den)+1)
    def ln(a):
        u,d=lognum(a.l)
        return Q(u//d-1,ce(*lognum(a.h))+1)
    def covers(a,b): return a.l<=b.l and b.h<=a.h
    def hull(a,b):
        if a.covers(b): return a
        d=(b.h-b.l)//8+10
        return Q(min(a.l,b.l-d),max(a.h,b.h+d))

def pt(v): return Q(v,v)
zero,one=pt(0),pt(S)
def vector(v): return '!['+','.join(map(str,v))+']'

class Expr:
    def __init__(self,op,*args):
        self.op,self.args=op,args
    def __neg__(self): return Expr('neg',self)
    def __add__(self,x): return Expr('add',self,x)
    def __sub__(self,x): return self+-x
    def __mul__(self,x): return Expr('mul',self,x)
    def __truediv__(self,x): return Expr('div',self,x)
    def ex(self): return Expr('exp',self)
    @lru_cache(None)
    def diff(self,n):
        op=self.op
        a=self.args[0]
        if op in ('const','time'): return C(0)
        if op=='state': return Expr('state',a+n)
        da=a.diff(n)
        if op=='neg': return -da
        if op=='exp': return self*da
        b=self.args[1]
        db=b.diff(n)
        if op=='add': return da+db
        if op=='mul': return da*b+a*db
        if op=='div': return (da-self*db)/b
        raise AssertionError(op)

def C(x): return Expr('const',x)
@lru_cache(None)
def field(first,order):
    if order:
        original=field(first,order-1)
        return original+[x.diff(len(original)) for x in original]
    r=Expr('time',0)
    l,t,k,z,b,y,p=[Expr('state',i) for i in range(7)]
    u=C(S)
    two=C(2*S)
    if first:
        v=(l-C(delta))*r
        w=(l-C(delta))*C(target)*(-v).ex()/(u-t)
        return [C(0),w/k,-v*w,w*(l*t).ex()]
    v=l-C(delta)+C(delta)*r
    a=d=C(0)
    for x in reversed(shape):
        d=d*(two*r-u)+a
        a=C(x)+a*(two*r-u)
    j=r*(u-r)
    early=C(tau)*(r+j*a)
    speed=C(tau)*(u+(u-two*r)*a+two*j*d)
    w=(C(delta)*C(target)*(-v).ex()-speed*p)/(u-t)
    return [C(0),w/k,-v*w,w*(l*t).ex()+(l-v)*(l*early).ex()*p*speed,
            speed*(u-early)*y*b.ex()/C(target),-speed*b*y,speed*(y-v*p)]

def compute(F,start,t,degree):
    x=[[a] for a in start]
    @lru_cache(None)
    def coeff(e,j):
        op=e.op
        a=e.args[0]
        if op=='const': return zero if j else pt(a)
        if op=='time': return t if not j else one if j==1 else zero
        if op=='state': return x[a][j]
        if op=='neg': return -coeff(a,j)
        if op=='exp':
            if not j: return coeff(a,0).ex()
            return sum((pt((i+1)*S)*coeff(a,i+1)*coeff(e,j-1-i) for i in range(j)),zero).by(j)
        b=e.args[1]
        if op=='add': return coeff(a,j)+coeff(b,j)
        if op=='mul': return sum((coeff(a,i)*coeff(b,j-i) for i in range(j+1)),zero)
        if op=='div':
            return (coeff(a,j)-sum((coeff(e,i)*coeff(b,j-i) for i in range(j)),zero))/coeff(b,0)
        raise AssertionError(op)
    for j in range(degree):
        for row,e in zip(x,F):
            row.append(coeff(e,j).by(j+1))
    return x

def step(F,start,t,dt,degree):
    whole=Q(t,t+dt)
    box=start
    for _ in range(20):
        slope=compute(F,box,whole,1)
        expanded=[b.hull(y+Q(0,dt)*v[1]) for y,b,v in zip(start,box,slope)]
        if expanded==box: break
        box=expanded
    else: raise ArithmeticError('Enclosure failed')
    center=compute(F,start,pt(t),degree-1)
    allcoeff=compute(F,box,whole,degree)
    end=[]
    for a,b in zip(center,allcoeff):
        v=b[-1]
        for c in reversed(a):
            v=c+pt(dt)*v
        end.append(v)
    return box,end

def integrate(l,degree,count,order):
    state=[l,zero,one,zero]
    if order: state+=[one,zero,zero,zero]
    if order>1: state+=state[4:]+[zero]*4
    dt=S//count
    assert dt*count==S
    for phase in [True,False]:
        F=field(phase,order)
        rows=[]
        if not phase:
            state=sum([state[j:j+4]+[zero,one if j==0 else zero,zero]
                       for j in range(0,len(state),4)],[])
        for i in range(count):
            box,z=step(F,state,i*dt,dt,degree)
            rows.append((state,box,z))
            state=z
            yield phase,i,rows[-1]

def residual(end):
    l,t,k,z=end[:4]
    m=(-l*(one-t)).ex()
    chi=m+pt(target)*l*(-l).ex()/k
    assert chi.h<S
    return l*(one-pt(target)-(-l).ex()*z)+k*m*chi.ln()

def anchors():
    for k in (-1,0,1):
        steps=list(integrate(pt(anchor+k*eta),20,32,0))
        out=residual(steps[-1][2][2])
        print(k,out.l,out.h,flush=True)
        assert out.h<=[196966,196897,196969][k+1]*10000
        assert out.l>=[196866,196793,196864][k+1]*10000
        yield k,steps
