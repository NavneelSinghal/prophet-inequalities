"""Pack the subdivision tree into independently checkable blocks for Lean."""
from pathlib import Path
from array import array
from window_work import work
from price_tree import generate


def read_trace():
    path=work/'price-tree-3-25-6-8-4-2-1.bin'
    return path.read_bytes() if path.exists() else generate()


class Tree:
    def __init__(self,data):
        self.data=data
        n=len(data)
        self.end=array('I',[0])*(n+1)
        self.cost=array('I',[0])*(n+1)
        for i in range(n-1,-1,-1):
            t=data[i]
            assert t<=26
            self.end[i]=(i+1 if t else self.end[self.end[i+1]])
            self.cost[i]=self.cost[i+1]+max(1,t-1)
        assert self.end[0]==n
    def weight(self,i):
        return self.cost[i]-self.cost[self.end[i]]
    def pack(self,i):
        out=bytearray()
        for k in range(i,self.end[i]):
            t=self.data[k]
            code=t-1 if t else 32+(self.end[k+1]-k-1)
            out.extend(code.to_bytes(2,'little'))
        return hex(int.from_bytes(out,'little'))
    def split(self,i):
        assert self.data[i]==0
        return i+1,self.end[i+1]
    def parts(self,budget,i=0,d=0,a=0):
        if self.weight(i)<=budget or self.data[i]:
            yield i,d,a
        else:
            for k,c in enumerate(self.split(i)):
                yield from self.parts(budget,c,d+1,2*a+k)
    def proof(self,i,d,a):
        return f"""public theorem t{i} : (addr {d} {a}).Excluded :=
  replay_sound (fuel := {56-d}) (w := {self.pack(i)}) (by decide +kernel)
"""


header="""module

public import ProphetSecretary.Proofs.Prices.Replay
namespace Sharp.Prices.Cert.Node
set_option maxHeartbeats 0
set_option maxRecDepth 8192
"""
footer="\nend Sharp.Prices.Cert.Node\n"


OUT=Path('ProphetSecretary/Proofs/Prices/Checks')
MOD='ProphetSecretary.Proofs.Prices.Checks.'


def plan(tree):
    batch=[]
    size=0
    for part in tree.parts(1200):
        wt=tree.weight(part[0])
        if size+wt>7900:
            yield batch
            batch=[]
            size=0
        batch.append(part)
        size+=wt
    if batch:
        yield batch


def write_once(path,data):
    if path.exists():
        if path.read_text()!=data:
            raise ValueError(f'Generated proof differs at {path}')
    else:
        with path.open('x') as out:
            out.write(data)


def generate_modules(tree,blocks):
    OUT.mkdir(exist_ok=True,parents=True)
    names=[]
    for num,batch in enumerate(blocks):
        name=f'Part{num:03d}'
        names.append(name)
        write_once(OUT/(name+'.lean'),header+'\n'+'\n'.join(tree.proof(*a) for a in batch)+footer)
    ends={i for batch in blocks for i,_,_ in batch}
    assembly=['module\n\n'+''.join('public import '+MOD+n+'\n' for n in names),
              'namespace Sharp.Prices.Cert.Node\nset_option maxHeartbeats 0\n']
    def prove(i,d,a):
        if i in ends:
            return f't{i}'
        l,r=tree.split(i)
        left=prove(l,d+1,2*a)
        right=prove(r,d+1,2*a+1)
        name='initial_excluded' if not i else f'j{i}'
        mode='public' if not i else 'private'
        assembly.append(f'{mode} theorem {name} : (addr {d} {a}).Excluded := join {d} {a} {left} {right}\n')
        return name
    assert prove(0,0,0)=='initial_excluded'
    write_once(OUT/'All.lean','\n'.join(assembly)+footer)
    return names
