"""Evaluate the expressions in repro/fixed-graph.txt on the certificate nodes."""
from fixed_offer.fixed_chunks import parse_leaf,GENERATED
from fixed_cert import Prices,Q,Node,S,exponent,ceil
from fixed_offer.direct_preflight import entry,cap,SAVED
from fixed_offer.direct_preflight import leaf
from fixed_offer.fixed_preflight import check_node

def read(path):
    gs={}
    for line in path.read_text().splitlines():
        op,*xs=line.split()
        if op=='graph':
            name,k,n=xs
            assert int(n)==int(k)+1
            g=gs[name]=[]
        else:g.append((op,xs[0] if op=='arg' else tuple(map(int,xs))))
    assert set(gs)=={'high','low'}
    return gs

def examples(high,idx,count):
    if high:
        m=parse_leaf(GENERATED/f'RaisedL{idx}.lean')
        l,L,a,A=m.l.lo,m.l.hi,m.a.lo,m.a.hi
        nodes=m.nodes
        z=m.z.lo
        q=exponent(-L)[0]
    else:
        (l,L,a,A,*_),(nodes,_,_,_)=leaf(SAVED,idx)
        H,_=cap(Q(l,L),Q(a,A))
    bot,top=Prices(L,A),Prices(l,a)
    take=range(len(nodes)) if not count else sorted({i*(len(nodes)-1)//max(count-1,1) for i in range(count)})
    for index in take:
        n=Node(*nodes[index])
        d={'llo':l,'lhi':L,'alo':a,'ahi':A}
        d.update(zip(("Node."+s for s in ("x","y","r","h","r0","h0","ru","ru'","hu","hu'")),n,strict=True))
        if high:
            x,y,p,f,t,c=check_node(n,top,bot,Q(z),q)
            d.update(q=q,zlo=z)
            d.update(zip(('Row.'+k for k in ('x','y','prof','neg','late','cost')),(x,y,p.hi,f,t.hi,c),strict=True))
        else:
            x,p,t,f=entry(top,bot,H,n)
            d.update(Hhi=H.hi,x=x,p=p,t=t,f=f+S)
        assert all(0<=v<2**144 for v in d.values())
        yield index,d

def program(g):
    lines=['def run(d):']
    ops=dict(hAdd='+',hMul='*',hSub='-',le='<=',lt='<',Eq='==',And='and',Or='or')
    ops.update({'and':'and','or':'or'})
    for i,(op,args) in enumerate(g):
        if op=='arg':expr=f"d[{args!r}]"
        elif op=='lit':expr=str(args[0])
        else:
            v=[f'v{j}' for j in args]
            if op in ops:expr=f'{v[0]} {ops[op]} {v[1]}'
            elif op=='neg':expr='-'+v[0]
            elif op=='true':expr='True'
            elif op=='decide':expr=v[0]
            elif op in ['min','max','ceil','hDiv']:
                expr=f'{op}({v[0]}, {v[1]})'
            elif op in ['ex0','ex1']:expr=f'exponent({v[0]})[{op[-1]}]'
            elif op=='ite':expr=f'{v[1]} if {v[0]} else {v[2]}'
            elif op in ['ifQ0','ifQ1']:
                j=int(op[-1])
                expr=f'{v[1+j]} if {v[0]} else {v[3+j]}'
            else:raise ValueError(op)
        lines.append(f'  v{i} = {expr}')
    lines.append('  return ['+','.join(f'v{j}' for j in range(len(g)))+']')
    return '\n'.join(lines)

def run(g):
    ns=dict(exponent=exponent,hDiv=lambda x,y:x//y if y else 0,ceil=lambda x,y:ceil(x,y) if y else 0)
    exec(program(g),ns)
    return ns['run']
