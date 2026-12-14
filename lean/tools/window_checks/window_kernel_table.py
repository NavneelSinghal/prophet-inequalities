"""Emit one table of kernel bounds per profile, shared by all its rows.
The C++ code just proposes integer witnesses. Lean checks links to earlier
blocks, both anchors, the polynomial signs and all the mesh bounds.
"""
import subprocess
from window_checks.window_kernel_sample import program
from window_work import change, compile_cpp, jobs, work, write
from window_checks.window_moment_profile import vector, joined
from window_checks.window_moment_cost import pack
from window_checks.window_quote import ROOT, ROWS, common_source
from window_checks.window_kernel_mesh import profile as mesh_source

Q=1<<50
def rectangles(pid):
    _,src=program(1)
    i=src.index('    for(int k : {left,right})')
    j=src.index('    cout<<"\\n";',i)
    src=src[:i]+src[j:]
    src=change(src,'     int next,firstTest,priceTest=-1;', '     int next,firstTest,priceTest=-1,id;')
    src=change(src,'     auto &rec=it.first->second;',r'''
     auto &rec=it.first->second;
     if(it.second)rec.id=cache.size()-1;''')
    src=change(src,'     if(!quoted)return {};',r'''
     cout<<"use "<<rec.id<<"\n";
     if(!quoted)return {};''')
    src=change(src,'   auto D=path.prepare(true,step,num,2);',r'''
   cout<<"next\n";
   auto D=path.prepare(true,step,num,2);''')
    name,q,rate,_=list(jobs())[pid]
    exe=compile_cpp(src,'replay-kernel-table',name=='base')
    cells=[]
    prev=[]
    refs={}
    with subprocess.Popen([exe,work/f'U{int(name=="base")}',work/f'profile{pid}',str(q),str(rate)],
                          stdout=subprocess.PIPE,text=True) as proc:
        for rid,c in enumerate(ROWS):
            if c!=pid:continue
            n=len(cells)
            for special in (False,True):
                lookup={}
                before=None
                for line in proc.stdout:
                    if line=='next\n':
                        assert not special
                        break
                    if line.startswith('use '):
                        k=int(line[4:])
                        a,e,l,r=cells[k][:4]
                        if a==0:before=None
                        if prev[k] is None:prev[k]=0 if before is None else before
                        if before is None:assert cells[k][4]==0
                        else:
                            y,z=cells[before],cells[k]
                            assert before<k and prev[k]==before and (y[1],y[2],y[3],y[6])==(a,l,r,z[4])
                            for j in (16,19,22):assert 4000*y[j]+y[j+1]*(y[1]-y[0]-1)<=4000*z[j]
                        before=k
                        assert (a,r) not in lookup
                        lookup[a,r]=k
                        continue
                    v=list(map(int,line.split()))
                    if len(v)==7:
                        assert special and len(cells)-n==v[2] and v[3]<=0<=v[4]
                        break
                    assert len(v)==25
                    for j in (18,21,24):v[j]+=4*Q
                    assert all(0<=x<2**64 for x in v)
                    cells.append(v)
                    prev.append(None)
                else:raise ValueError((pid,rid,special))
                refs[rid,special]=lookup
        assert not proc.stdout.read() and proc.wait()==0
    assert all(x is not None for x in prev)
    return cells,prev,refs

def header(pid):
    ids=[i for i,c in enumerate(ROWS) if c==pid]
    ns=f'Sharp.Windows.StripDP.Poly.KernelChecks.K{pid:03}'
    return ids,ns,f"""module
public import ProphetSecretary.Proofs.Windows.StripKernelTable
public import ProphetSecretary.Proofs.Windows.MomentChecks.Profile{pid:03}
public import ProphetSecretary.Proofs.Windows.KernelMeshChecks.M{pid:03}

@[expose] public section
noncomputable section
namespace {ns}
open Sharp.Windows.Strip PackedMoment BudgetChecks.B{pid:03} MomentChecks.Profile{pid:03}
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
"""

def source(pid,cells,prev,block=64):
    ids,ns,out=header(pid)
    mesh=f'Poly.MeshChecks.M{pid:03}'
    records=[pack(c,64) for c in cells]
    out+='\ndef raw := '+vector(records,1600,8)+'\n'
    def read(i):
        return f'Nat.land (Nat.shiftRight w {64*i}) 18446744073709551615'
    out+=f"""
def cell (i : ℕ) : Poly.Strip :=
  let w := raw i
  ⟨{','.join(map(read,range(25)))}⟩
def data : Poly.Table := ⟨{len(prev)},cell,{vector(prev,max(1,max(prev).bit_length()),128)}⟩
def item := data.check input{ids[0]:03} s {mesh}.mesh
"""
    ok=[]
    for i in range(0,len(prev),block):
        part=f'p{i:06}'
        ok.append(part)
        out+=f'theorem {part} : Span item {i} {min(len(prev),i+block)} := Span.prove (by decide +kernel)\n'
    out+=f'theorem tested : Span item 0 data.n := {joined(ok)}\n'
    for k in ids:
        test='tested' if k==ids[0] else f'(Poly.Table.reuse (p:=input{ids[0]:03}) rfl tested)'
        out+=f"""
theorem valid{k:03} : data.Valid (input{k:03}.full Saved.row{k:03}) :=
  Poly.Table.valid ⟨BudgetChecks.B{pid:03}.valid{k:03},header,checked{k:03}⟩
    {mesh}.valid{k:03} {test}
"""
    return out+f"\n#print axioms valid{ids[-1]:03}\nend {ns}\n"

def output(relative,text):
    path=ROOT/relative
    path.parent.mkdir(parents=True,exist_ok=True)
    write(path,text)
    print(path,len(text.encode()),flush=True)

def common(pid):
    first=ROWS.index(pid)
    output(f'QuoteChecks/Q{first:03}.lean',common_source(first))
    output(f'KernelMeshChecks/M{pid:03}.lean',mesh_source(pid))
