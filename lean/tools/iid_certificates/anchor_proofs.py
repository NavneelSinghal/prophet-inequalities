"""Generate the three high-precision anchor calculations."""
import re, subprocess, sys
from pathlib import Path

base='ProphetSecretary.Proofs.IID'
root=Path(base.replace('.','/'))
dest=root/'AnchorChecks'
names=['Left','MiddlePoint','Right']

def write(p,s):
    if not p.exists():
        with p.open('x') as f:f.write(s)
    elif p.read_text()!=s:raise ValueError(f'{p} differs')

def part(name,k):
    n=f'{name}Part{k:02}'
    i=2*(k%16)
    text=subprocess.check_output([sys.executable,'-B','tools/middle_verified.py',name,
        'first' if k<16 else 'second',str(i),str(i+1)],text=True)
    assert len(re.findall(r'^theorem checked_',text,re.M))==2
    write(dest/(n+'.lean'),text)
    return n

def finish(name):
    s=(root/'MiddleChecks'/(name+'.lean')).read_text()
    for i in range(32):
        if name=='Left' and i==0:continue
        ident=f'{name}Part{i:02}'
        old=base+'.MiddleChecks.'+ident
        assert s.count(old)==1
        s=s.replace(old,base+'.AnchorChecks.'+ident)
    s+='\n#print axioms Sharp.IID.Middle.Checks.'+name+'.verified\n'
    write(dest/(name+'.lean'),s)
