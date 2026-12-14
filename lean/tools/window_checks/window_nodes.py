"""Encode the initial polygon witnesses and the integer checks at their nodes."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path
from window_initial import D, S, TARGETS, Node, floor, primitive, log_bounds, exp_lo

def number(x):
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'

def tuple_q(*values):
    return '⟨'+','.join(map(number,values))+'⟩'

def signature(n):
    e=','.join(map(number,n.e))
    return '⟨'+','.join(map(number,(n.y,n.b,n.M,n.k,n.H,n.A)))+f',(fun j => [{e}][j]?.getD 0)⟩'

def point(n,r):
    v,w,_=n.val(r)
    lo,hi=(0,0) if r<=n.k else log_bounds(r/n.k)
    return tuple_q(r,lo,hi,exp_lo(n.b*v),exp_lo(n.b*w)+F(4,D))

def witness(n,l,h,data):
    if not data:
        assert n.point(h)[4]<=n.y
        return '.none'
    contacts=[tuple_q(F(u,D),*n.line(u)) for u in data]
    a,d=n.line(data[0])
    if len(contacts)==1:
        x=None
        assert a<=n.point(l)[3]
    else:
        aa,dd=n.line(data[1])
        assert (a<=n.point(l)[3] or d==0) and n.point(h)[4]<=aa and a<aa and d<=dd
        x=(dd-d)/(aa-a)
    for t in ((l+h)/2,l,h):
        v,s,E,_,_=n.point(t)
        def lower(r):
            dt=r-t
            if x is None:
                return v+s*dt+a*E*(1+n.b*s*dt)-r-d
            return v+s*dt+a*x-d-x*(t+(1-n.b*s*t)*dt)/E
        if min(lower(l),lower(h))>=0:
            return ('.one ' if x is None else '.two ')+point(n,t)+' '+' '.join(contacts)
    raise ValueError('missing contact')

def piece_list(n,pieces):
    l=n.y
    claims=[]
    for end,lines in pieces:
        h=F(end,D)
        claims.append('('+point(n,h)+','+witness(n,l,h,lines)+')')
        l=h
    assert l==1
    return '[\n    '+',\n    '.join(claims)+']'

def rows(name,data):
    g=F(TARGETS[name],S)
    U=[-floor(-g/(1-g*(1-F(j,100))),S) for j in range(101)]
    for idx,cert in enumerate(data):
        C=[min(v,240000000) for v in U]
        gap=primitive(U,F(1))-1
        V=U[:]
        assert len(cert)==99
        for i,row in enumerate(cert,1):
            n=Node(g,U,C,gap,i)
            d=n.verify(row)
            V[i]=min(U[i],V[i-1],-floor(-g/(1-g*d),S))
            yield idx,i,n,d,row[1],U,V
        U=V

def emit(tag,n,d,pieces):
    return f"""def n{tag} : Node := {signature(n)}
def start{tag} : Point := {point(n,n.y)}
def steps{tag} : List (Point × Support) := {piece_list(n,pieces)}
theorem pass{tag} : n{tag}.check {number(d)} start{tag} steps{tag} = true := by decide +kernel
"""

header="""module

public import ProphetSecretary.Proofs.Windows.StripExactNode

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Sharp.Windows.Strip.Exact.Input
"""
footer='end Sharp.Windows.Strip.Exact.Input\n'

def main():
    parser=ArgumentParser()
    parser.add_argument('witness',type=Path)
    parser.add_argument('--target',choices=TARGETS,default='base')
    parser.add_argument('--round',type=int,default=0)
    parser.add_argument('--node',type=int,default=1)
    args=parser.parse_args()
    data=json.loads(args.witness.read_text())[args.target]
    for j,i,n,d,steps,_,_ in rows(args.target,data):
        if (j,i)==(args.round,args.node):
            print(header,emit(f'{args.target}{j}_{i}',n,d,steps),footer,sep='\n')
            return
    raise ValueError('node outside the supplied certificate')
