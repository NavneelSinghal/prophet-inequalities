"""Emit the forced lines in the distinguished offer’s prefix sum."""
from hashlib import sha256
import json
import os
import subprocess

from window_checks.window_budget import candidates
from window_checks.window_control_cost import LEDGER
from window_dp_preflight import measured
from window_work import change, jobs, work, write


def binary(base):
    code = measured(candidates)
    assert sha256(code.encode()).hexdigest() == json.loads(LEDGER.read_text())["code_sha256"]
    code = change(code," struct Data { long long rectangles=0;",r"""
 struct Data { long long rectangles=0;
   vector<array<X,3>> forcedLines;
   static void emit(X v) {
     if(v<0) { cout<<'-'; v = -v; }
     if(v>=10)emit(v/10);
     cout<<int(v%10);
   }""")
    code = change(code, "       if(e*(S/M)<=b.qs)for(int i=a;i<e;i++)v+=X(prefixCost[i])*CS;",
                  """       if(e*(S/M)<=b.qs)for(int i=e-1;i>=a;i--) {
         X q=X(prefixCost[i])*CS;
         v+=q;
         out.forcedLines.push_back({1,q,q});
       }""")
    code = change(code, "         auto tail=strips.back()[k-1][2];",
                  """         auto tail=strips.back()[k-1][2];
         out.forcedLines.push_back({s,tail.c,tail.d});""")
    code = change(code,"   Z solve(Z lift)const{",r"""
   Z solve(Z lift)const{
     X twice=0,actual=0;
     cout<<"lines "<<forcedLines.size()<<'\n';
     for(auto v:forcedLines) {
       X s=v[0],x=v[1]*(unit/CS)-unit*lift,y=v[2]*(unit/CS)-unit*lift;
       twice+=s*(x+(s==1?x:y));
       emit(s); cout<<' '; emit(x); cout<<' '; emit(y); cout<<'\n';
     }""")
    code = change(code,"Proof::presteps+=s; A.back()+=",
                  "Proof::presteps+=s; actual+=(unit/CS)*b.fixed-unit*b.s*lift; A.back()+=")
    code = change(code,"     assert(idx==int(coeff.size()));",
                  "     assert(twice<=2*actual && idx==int(coeff.size()));")
    path = work/f"control-prefix-{int(base)}-{sha256(code.encode()).hexdigest()[:14]}"
    if not path.exists():
        temp = work/"control-prefix-build"
        temp.mkdir(exist_ok=True)
        flags = ["-DBASELINE"] if base else []
        subprocess.run(["g++","-std=c++17","-O3","-UNDEBUG",*flags,"-x","c++","-","-o",path],
                       input=code,text=True,check=True,timeout=60,env={**os.environ,"TMPDIR":str(temp.resolve())})
    return path


def prefix_lines(pid):
    """Return {row id: [(length,first,last), ...]} in backwards DP order."""
    part,star,rate,rows = list(jobs())[pid]
    base = part=="base"
    source = work/f"profile{pid}"
    assert source.read_text().splitlines() == ["1",*rows]
    command = [binary(base),work/f"U{int(base)}",source,str(star),str(rate)]
    stream = iter(subprocess.check_output(command,text=True,timeout=90).splitlines())
    data = {}
    ids = [r for r,c in enumerate(candidates) if c[0]==pid]
    for rid,row in zip(ids,rows[2:],strict=True):
        assert next(stream)=="lines 0"
        tag,n = next(stream).split()
        assert tag=="lines"
        values = [tuple(map(int,next(stream).split())) for _ in range(int(n))]
        result = list(map(int,next(stream).split()))
        assert result[1]==int(row.split()[0])==candidates[rid][1] and result[3]<=0 and result[4]>=0
        assert sum(s for s,x,y in values)==result[-1]
        data[rid] = values
    assert not list(stream)
    return data


def attachment(rid,k,lines):
    assert sum(s for s,x,y in lines)==k
    cells = ",\n  ".join(f"⟨{s},{x},{y}⟩" for s,x,y in lines)
    test = f"(input{rid:03}.full Strip.Saved.row{rid:03})"
    return f"""
def prefixLines : List PrefixLine := [
  {cells}]
theorem prefixChecked : prefixCheck {k} (2*Distinguished.cost) prefixLines = true := by decide +kernel

theorem prefixCost (hf : PrefixFees {test} {k} prefixLines) :
    accumulated {test} true {k} ≤ Integer.price Distinguished.cost :=
  PrefixFees.cost hf prefixChecked
"""
