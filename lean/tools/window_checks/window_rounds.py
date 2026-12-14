"""Generate Lean proofs for six improvements of the two initial polygons."""
from fractions import Fraction as F
from pathlib import Path
from window_checks.window_nodes import rows,emit,number,TARGETS,S

root=Path('ProphetSecretary/Proofs/Windows/PolygonChecks')
prefix='ProphetSecretary.Proofs.Windows.PolygonChecks.'
namespace='Sharp.Windows.Strip.Exact.Input'

def header(*deps):
    return ('module\n\npublic import ProphetSecretary.Proofs.Windows.StripRound\n'
            +''.join(f'public import {prefix}{x}\n' for x in deps)
            +'\n@[expose] public section\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\n'
            +f'namespace {namespace}\n\n')

def save(name,text):
    out=root/(name+'.lean')
    data=text+f'\nend {namespace}\n'
    if out.exists(): assert out.read_text()==data
    else: out.write_text(data)

def table(name,v):
    values=','.join(number(F(z,S)) for z in v)
    return f'def {name} : Vertices := fun j => #[{values}][j]?.getD 0\n'

def step(name,row):
    j,i,n,d,pieces,_,_=row
    tag=f'{name}{j}_{i}'
    return emit(tag,n,d,pieces)+f"""
theorem proof{tag} : Advance g{name} v{name}{j} v{name}{j+1} {i-1} {i} :=
  advance pass{tag} (by decide +kernel)

"""

def join(items):
    if len(items)==1: return items[0]
    m=len(items)//2
    return f'(Advance.join {join(items[:m])} {join(items[m:])} (by decide))'

def generate(data,name,pilot):
    entries=list(rows(name,data[name][:1] if pilot else data[name]))
    vs=[entries[0][-2]]+[t[-1] for t in entries if t[1]==99]
    count=len(vs)-1
    tables=header()+f'def g{name} : ℚ := {number(F(TARGETS[name],S))}\n'
    tables+=''.join(table(f'v{name}{j}',v) for j,v in enumerate(vs))
    tables+=f'\ntheorem bound{name}0 : Covers g{name} v{name}0 := start (by decide +kernel)\n'
    if pilot:
        print(tables)
        for i in [1,48,99]: print(step(name,entries[i-1]))
        print('end '+namespace)
        return
    root.mkdir(exist_ok=True)
    save('Table'+name,tables)
    top=[]
    for j in range(count):
        mods=[]
        for h in range(0,99,9):
            mod=f'P{name}{j}_{h//9}'
            mods.append(mod)
            group=entries[j*99+h:j*99+h+9]
            s=header('Table'+name)+''.join(step(name,x) for x in group)
            s+=f'theorem block{mod} : Advance g{name} v{name}{j} v{name}{j+1} {h} {h+9} :=\n  '
            s+=join([f'proof{name}{j}_{x[1]}' for x in group])+'\n'
            save(mod,s)
        top.extend(mods)
    s=header(*top)
    for j in range(count):
        s+=f'theorem bound{name}{j+1} : Covers g{name} v{name}{j+1} :=\n  finish\n    '
        s+=join([f'blockP{name}{j}_{i}' for i in range(11)])
        s+=f'\n    bound{name}{j} (by decide +kernel) (by decide +kernel) (by decide +kernel)\n\n'
    save('All'+name,s)
