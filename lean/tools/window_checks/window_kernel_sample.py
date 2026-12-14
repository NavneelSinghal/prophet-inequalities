"""Read polynomial inputs for the verified window rectangles."""
from pathlib import Path
import subprocess
from window_checks.window_strip_dp import dp
from window_work import change, compile_cpp, jobs, work, write

def program(stride):
    rows=[list(map(int,l.split())) for l in Path('inputs/secretary/windows/strip-candidates.txt').read_text().splitlines()]
    source=change(dp(rows),'  kfix+=bump>0;',r'''
  static int count=0;
  if(count++%STRIDE==0){
    cout<<a<<" "<<e<<" "<<l<<" "<<r<<" "<<left<<" "<<right<<" "<<next;
    for(X z : {r0.hi,r1.hi,h0.hi,h1.hi,et.hi,ea.hi,ec.hi,ll.lo-el,(ll-lr).hi}){
      assert(z==Z(z));cout<<" "<<Z(z);
    }
    for(int j=0;j<3;j++)cout<<" "<<offset[j]+bump<<" "<<speed[j]<<" "<<lower[j]-down;
    for(int k : {left,right})for(int h=0;h<=Aord;h++)
       cout<<" "<<grid.mom[k].T[h]<<" "<<grid.mom[k].Q[h];
    cout<<"\n";
  }
  kfix+=bump>0;'''.replace('STRIDE',str(stride)))
    return rows,source

def collect(ids, stride):
    rows,source=program(stride)
    cases=list(jobs())
    for i in ids:
        name,q,rate,_=cases[i]
        base=name=='base'
        exe=compile_cpp(source,'replay-poly-sample',base)
        out=subprocess.check_output([exe,work/f'U{int(base)}',work/f'profile{i}',str(q),str(rate)],text=True)
        items=[list(map(int,line.split())) for line in out.splitlines()]
        tests=[row for row in items if len(row)==7]
        vals=[row for row in items if len(row)!=7]
        assert len(tests)==sum(row[0]==i for row in rows) and all(t[3]<=0<=t[4] for t in tests)
        assert all(len(v)==125 for v in vals) and len(vals)==(sum(t[2] for t in tests)+stride-1)//stride
        dest=work/f'kernel-sample-{i}-{stride}.txt'
        write(dest,''.join(' '.join(map(str,v))+'\n' for v in vals))
        print(dest,len(vals),'rectangles',min(min(v[7:]) for v in vals),[min(v[j] for v in vals) for j in range(7,25)])
