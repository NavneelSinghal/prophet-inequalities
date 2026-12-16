"""Encode the two rank intervals and the cover of the middle-rate range."""
import json
from pathlib import Path
from iid_certificates.middle_check import S, Q, anchor, eta, anchors, vector

work=Path('.lake/window-work')
root=Path('ProphetSecretary/Proofs/IID/MiddleChecks')
base='ProphetSecretary.Proofs.IID.MiddleChecks'
namespace='Sharp.IID.Middle.Checks'
header="""@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Sharp.IID.Middle Sharp.IID.Middle.Model Sharp.IID.Middle.Cell Sharp.IID.Middle.Cover
"""

def vec(a):
    return vector(Q(*x) for x in a)

def tree(items,op):
    if len(items)==1: return items[0]
    k=len(items)//2
    return f'({op} {tree(items[:k],op)} {tree(items[k:],op)})'

def save(path,src):
    if path.exists() and path.read_text()==src: return
    path.write_text(src)

def add_sweep(out,checks,proof,rows,order,pre,rate):
    for first,t,x,z in [(True,'f','U','X'),(False,'s','V','Y')]:
        t,x,z=(pre+p for p in (t,x,z))
        fs=[r for p,i,r in rows if p==first]
        count=len(fs)
        n=len(fs[0][0])
        F='Fields.'+('first' if first else 'second')
        for _ in range(order): F=f'(Expr.augment {F})'
        if order:
            start=f'init{order} {rate}' if first else f'next{order} {rate} X'
        else:
            start=f'startFirst {rate}' if first else f'startSecond {rate} {pre}X'
        hull=[(min(b[i][0] for _,b,_ in fs),max(b[i][1] for _,b,_ in fs)) for i in range(n)]
        out.append(f'def {x} : Box {n} := {vec(hull)}')
        out.append(f'def {z} : Box {n} := {vec(fs[-1][2])}')
        out.append(f'def {t}0 : Point {n} := ⟨0,{start}⟩')
        parts=[]
        for i,(state,box,end) in enumerate(fs):
            if i: assert state==fs[i-1][2]
            endval=vec(end) if i+1<count else z
            out.append(f'def {t}{i+1} : Point {n} := ⟨{(i+1)*S//count},{endval}⟩')
            out.append(f'def {t}Step{i} : Step {n} := ⟨{19 if count==32 else 6},{vec(box)},{t}{i+1}⟩')
            key=f'{t}Ok{i}'
            checks.append((key,f'chain {F} {x} {t}{i+1} {t}{i} [{t}Step{i}] = true'))
            parts.append(f'(chain_sound hs.{key})')
        proof.append(f'  have {t}Seg : Segment {F} {x} {t}0 {t}{count} :=\n    '+tree(parts,'Segment.trans'))

def emit(name,data,k):
    decl=['module\n\npublic import ProphetSecretary.Proofs.IID.MiddleAnchor\n',header,
          'namespace '+namespace+'.'+name+'\n']
    checks=[]
    proof=[]
    if k is None:
        a,b,L,order,H,rows,mid=data
        decl.append(f'def L : Q := {Q(*L)}')
        add_sweep(decl,checks,proof,rows,order,'','L')
        goal=f'Block {"outer" if mid else "center"} {a} {b}'
        if mid:
            m=(a+b)//2
            add_sweep(decl,checks,proof,mid[1],0,'m',f'(Q.exact {m})')
            proof.append(f'  have hm := at_point (m := {m}) (X := mX) (Y := mY) mfSeg msSeg (by decide +kernel) (by decide +kernel)')
            proof.append('  exact outer_cell (L := L) (X := X) (Y := Y) fSeg sSeg (by decide +kernel) hm (by decide +kernel)')
        else:
            assert order==2
            proof.append('  exact central_cell (L := L) (X := X) (Y := Y) fSeg sSeg (by decide +kernel) (by decide +kernel)')
    else:
        m=anchor+k*eta
        add_sweep(decl,checks,proof,data,0,'',f'(Q.exact {m})')
        at=['(anchorRate - 1/10^16)','anchorRate','(anchorRate + 1/10^16)'][k+1]
        proof.append(f'  have h := at_point (m := {m}) (X := X) (Y := Y) fSeg sSeg (by decide +kernel) (by decide +kernel)')
        proof.append(f'  rw [show Q.val {m} = {at} by norm_num [Q.val,Q.scale,anchorRate]] at h')
        if k:
            val=196966 if k<0 else 196969
            goal=f'10^36 * canonical {at} ≤ {val}'
            proof.append(f'  simpa only [Int.cast_ofNat] using anchorHigh (a := {val}) h (by decide +kernel)')
        else:
            goal='196793 ≤ 10^36 * canonical anchorRate'
            proof.append('  exact anchorLow h (by decide +kernel)')
    decl.append('\nstructure Steps : Prop where')
    decl.extend(f'  {key} : {check}' for key,check in checks)
    decl.append(f'\ntheorem conclude (hs : Steps) : {goal} := by')
    decl.extend(proof)
    decl.append('\nend '+namespace+'.'+name+'\n')
    save(root/(name+'Data.lean'),'\n'.join(decl))
    tests=[f'module\n\npublic import {base}.{name}Data\n',header,'namespace '+namespace+'.'+name+'\n']
    def proofs(batch):
        return [f'theorem checked_{key} : {check} := by decide +kernel' for key,check in batch]
    if k is None:
        tests.extend(proofs(checks))
    else:
        imports=[]
        for start in range(0,len(checks),2):
            mod=f'{name}Part{start//2:02}'
            imports.append(f'public import {base}.{mod}')
            fragment=tests+proofs(checks[start:start+2])+['end '+namespace+'.'+name+'\n']
            save(root/(mod+'.lean'),'\n'.join(fragment))
        tests[0]='module\n\n'+'\n'.join(imports)+'\n'
    tests.append(f'\ntheorem verified : {goal} := conclude')
    tests.append('  ⟨'+', '.join('checked_'+key for key,check in checks)+'⟩\n')
    tests.append('end '+namespace+'.'+name+'\n')
    save(root/(name+'.lean'),'\n'.join(tests))

def generate(select):
    root.mkdir(exist_ok=True)
    data=[c for i in range(300,550,5) for c in json.loads((work/f'middle-stage-{i}.json').read_text())]
    assert data[0][0]==300*S//1000 and data[-1][1]==550*S//1000
    assert all(x[1]==y[0] for x,y in zip(data,data[1:]))
    groups=[[],[],[]]
    names=[]
    for i,c in enumerate(data):
        name=f'Cell{i:03}'
        if not select or name in select: emit(name,c,None)
        groups[0 if c[1]<=405*S//1000 else 2 if c[0]>=410*S//1000 else 1].append(name)
        names.append(name)
    if not all((work/f'anchor-stage-{k}.json').exists() for k in (-1,0,1)):
        for k,rows in anchors():
            save(work/f'anchor-stage-{k}.json',json.dumps(rows))
    for k,name in enumerate(['Left','MiddlePoint','Right'],-1):
        if not select or name in select: emit(name,json.loads((work/f'anchor-stage-{k}.json').read_text()),k)
        names.append(name)
    if select: return
    def extract(ns,h):
        if len(ns)==1: return {ns[0]:f'({ns[0]}.conclude {h})'}
        k=len(ns)//2
        return extract(ns[:k],h+'.1')|extract(ns[k:],h+'.2')
    proofs=extract(names,'h')
    goal='Bounds canonical ∧ ∀ l ∈ Set.Icc (0.30:ℝ) 0.55, Implements l (canonical l)'
    src=['module\n']+[f'public import {base}.{name}Data' for name in names]
    src+=['',header,'namespace '+namespace,'',
          'def Conditions : Prop :=\n  '+tree([n+'.Steps' for n in names],'And')+'\n',
          'theorem of_conditions (h : Conditions) : '+goal+' :=',
          '  Cover.conclude']+['    '+tree([proofs[n] for n in g],'Block.join') for g in groups]
    src+=['    '+' '.join(proofs[n] for n in names[-3:])+'\n','end '+namespace+'\n']
    save(root/'Coverage.lean','\n'.join(src))
    src=['module\n']+[f'public import {base}.{name}' for name in names]
    src+=['',header,'namespace '+namespace,'','theorem verified : '+goal+' :=',
          '  Cover.conclude']+['    '+tree([n+'.verified' for n in g],'Block.join') for g in groups]
    src+=['    Left.verified MiddlePoint.verified Right.verified\n','end '+namespace+'\n']
    save(root/'All.lean','\n'.join(src))
