"""Specialization bits for the checked arithmetic graph. Each bit chooses
which sign or branch lemma to apply. Lean checks the tests in that lemma."""
from fixed_offer.fixed_graph import read,run,examples

def hints(g,v):
    assert v[-1] is True
    bits=0
    signs=[]
    for i,(op,a) in enumerate(g):
        bit=neg=False
        if op=='neg':
            neg=not signs[a[0]]
        elif op=='hMul':
            neg=signs[a[0]]!=signs[a[1]]
        elif op in ('hDiv','ceil'):
            assert not signs[a[1]]
            neg=signs[a[0]]
        elif op in ('hAdd','hSub'):
            neg=signs[a[0]]
            if neg!=(signs[a[1]]!=(op=='hSub')):
                bit=abs(v[a[0]])>=abs(v[a[1]])
                if not bit:neg=not neg
        elif op in ('ifQ0','ifQ1','ite'):
            bit=v[a[0]]
            if op=='ite':neg=signs[a[1 if bit else 2]]
            else:neg=signs[a[(1 if bit else 3)+int(op[-1])]]
        elif op=='min':neg=signs[a[0]] or signs[a[1]]
        elif op=='max':neg=signs[a[0]] and signs[a[1]]
        elif op in ('ex0','ex1'):
            assert abs(v[a[0]])<=10**40
        assert not v[i] or (v[i]<0)==neg,(i,op,neg,v[i])
        signs.append(neg)
        if bit:bits|=1<<i
    return bits
