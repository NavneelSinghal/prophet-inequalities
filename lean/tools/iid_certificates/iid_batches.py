"""Emit Lean certificates from candidate local polynomial barriers."""
from pathlib import Path
from iid_certificates.iid_barrier import S

prefix="ProphetSecretary.Proofs.IID"
ns="Sharp.IID.Upper.Barrier"
root=Path("ProphetSecretary/Proofs/IID/Checks")

def row(x):
    return '['+','.join(map(str,x))+']'

def cuts(xs):
    def cut(x):
        return '.start' if x==[0] else '.stop' if x==[S] else '.middle '+row(x)
    return '⟨'+','.join(map(cut,xs))+'⟩'

def left(r):
    a,h,v,w,V,W=r[:6]
    return f'⟨{a},{v},{w}⟩'

def right(r):
    a,h,v,w,V,W=r[:6]
    return f'⟨{a+h},{V},{W}⟩'

def entry(r):
    a,h,v,w,V,W,cost,P,Q,X,Y=r
    return f'(⟨{a},{h},{row(P)},{row(Q)},{cuts(X)},{cuts(Y)}⟩,{right(r)})'

def proof(rs,k):
    src=',\n    '.join(map(entry,rs))
    return f"""def cert{k} : List (Step × Point) :=
  [ {src} ]

theorem check{k} : Check {left(rs[0])} {right(rs[-1])} cert{k} = true := by
  decide +kernel
"""

def body():
    return f"""module

public import {prefix}.BarrierCheck

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace {ns}
"""

def blocks(rows):
    part=[]
    work=0
    for r in rows:
        if part and (len(part)>=12 or work+r[6]>132000):
            yield part
            part=[]
            work=0
        part.append(r)
        work+=r[6]
    if part:
        yield part

def emit(path,src):
    if path.exists():
        assert path.read_text()==src, path
    else:
        with path.open('x') as out:
            out.write(src)

def generate(rows):
    parts=list(blocks(rows))
    assert left(rows[0])=='⟨0,0,0⟩' and rows[-1][0]+rows[-1][1]==S
    assert all(right(r)==left(s) for r,s in zip(rows,rows[1:]))
    root.mkdir(exist_ok=True,parents=True)
    names=[]
    for i,rs in enumerate(parts):
        name=f'Part{i:03}'
        names.append(f'{prefix}.Checks.{name}')
        emit(root/(name+'.lean'),body()+'\n'+proof(rs,i)+f'\nend {ns}\n')
    src=['module','',f'public import {prefix}.BarrierChain']
    src.extend('public import '+m for m in names)
    src.extend(['','@[expose] public section','set_option maxHeartbeats 0',
        'set_option maxRecDepth 8192',f'namespace {ns}',''])
    def joint(lo,hi):
        if hi-lo==1:
            return f'(checked check{lo})'
        k=(lo+hi)//2
        a=joint(lo,k)
        b=joint(k,hi)
        name='initial' if lo==0 and hi==len(parts) else f'join_{lo}_{hi}'
        src.extend([f'theorem {name} : Link {left(parts[lo][0])} {right(parts[hi-1][-1])} :=',
                    f'  Link.trans {a} {b}',''])
        return name
    joint(0,len(parts))
    src.extend(['theorem upper_online {v w : ℝ → ℝ} (hl : limiting stream v w) : w 1 ≤ onlineUpper :=',
        '  finish initial (by decide +kernel) (by decide +kernel) hl','',f'end {ns}',''])
    emit(root/'All.lean','\n'.join(src))
    return names,parts

def build(opt,names,parts):
    import os,subprocess
    from time import monotonic
    from datetime import datetime
    from concurrent.futures import ThreadPoolExecutor
    def compile_one(i):
        start=monotonic()
        result=subprocess.run([opt.lake,'build',names[i]],env={**os.environ,'LEAN_NUM_THREADS':'1'},
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if result.returncode:
            print('ERROR',names[i], [s[:180] for s in result.stdout.splitlines() if s.startswith('error:')][:10],flush=True)
        print(datetime.now().isoformat(timespec='seconds'),names[i],sum(x[6] for x in parts[i]),
              round(monotonic()-start,1),'s',result.returncode,flush=True)
        return result.returncode
    with ThreadPoolExecutor(opt.workers) as pool:
        return list(pool.map(compile_one,range(opt.start,opt.end or len(names))))
