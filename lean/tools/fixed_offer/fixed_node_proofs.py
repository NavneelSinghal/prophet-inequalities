"""Specialize the fixed-offer graph to real saved nodes, with a proof
for every branch and every subtraction. Neither the hint nor its generator
is trusted. The Lean target is the unmodified node predicate."""
from fixed_offer.fixed_graph_hints import hints
from fixed_offer.fixed_graph import read,run,examples,GENERATED,parse_leaf,SAVED,leaf,Node,Q
from window_work import work,write

def load(high,idx):
    if high:
        m=parse_leaf(GENERATED/f'RaisedL{idx}.lean')
        return m.box(),m.nodes,None
    (l,L,a,A,*_),(nodes,losses,_,_)=leaf(SAVED,idx)
    return '⟨'+','.join(t.lean() for t in (Q(l,L),Q(a,A),Q(0)))+'⟩',nodes,losses

def datum(high,d,losses,i):
    if high:
        fields=[d['Row.'+k] for k in ('x','y','prof','neg','late','cost')]
    else:
        fields=[d[k] for k in ('x','p','t','f')]+[losses[i]]
    assert all(0<=v<2**144 for v in fields)
    return sum(int(v)<<(144*j) for j,v in enumerate(fields))

header="""import ProphetSecretary.Proofs.Fixed.CertSignNodes
open Lean Meta Sharp.Fixed.Cert Sharp.Fixed.Cert.SignGraph
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 800
"""
