"""Combine the profile, mesh and discount bounds for one window row."""
import re
from window_checks import window_profile_batch as profile
from window_checks import window_mesh as mesh
from window_checks import window_budget as budget
from window_checks import window_prefix as prefix
from window_checks import window_discount_batch as discount
from window_work import nat_vector
from window_work import write

def compact(text):
    """Replace 64-entry decimal array blocks by a binary integer expression."""
    def encode(m):
        bits=int(m[1])
        chunks=[int(x) for x in m[2].split(',')]
        assert all(0<=c<1<<(64*bits) for c in chunks)
        if not bits:return "(fun _ : ℕ => (0:ℕ))"
        mask=(1<<bits)-1
        values=[(c>>(k*bits))&mask for c in chunks for k in range(64)]
        for j,c in enumerate(chunks):
            assert c==sum(v<<(k*bits) for k,v in enumerate(values[64*j:64*j+64]))
        return nat_vector(values,bits)
    result=re.sub(r'packed (\d+) #\[([\s\d,]+)\]',encode,text)
    assert 'packed ' not in result
    return result

def combined(i,fast=True,reuse=False):
    skip=(2 if i<=84 else 1) if reuse else 0
    modules=[g.generate(i) for g in (profile,mesh,budget,prefix,discount)[skip:]]
    modules.append(discount.complete(i))
    imports=[]
    bodies=[]
    for src in modules:
        head,body=src.split('@[expose] public section',1)
        for line in head.splitlines():
            if 'import ' not in line or line in imports:continue
            part=re.search(r'\.(Profile|Mesh|Budget|Prefix|Discount)Checks\.[PMBRD]\d{3}$',line)
            if part and part[1] not in ('Profile','Mesh')[:skip]:
                continue
            imports.append(line)
        bodies.append(compact(body) if fast else body)
    return ('module\n\n'+'\n'.join(imports)+'\n\n@[expose] public section\n'
            'set_option Elab.async false\n'+'\n'.join(bodies))
