"""Extract the window controls and compare signed and shifted integer bounds."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from window_dp_preflight import measured
from window_work import change, jobs, work

NAMES = "len ba be bm j x right top f tail g curv first last cost debit".split()

LEDGER = work/"window-dp-counts-a6d68619f01f.json"


def binary(base):
    rows = [list(map(int,s.split())) for s in Path("inputs/secretary/windows/strip-candidates.txt").read_text().splitlines()]
    code = measured(rows)
    assert sha256(code.encode()).hexdigest() == json.loads(LEDGER.read_text())["code_sha256"]
    code = change(code, "   Z solve(Z lift)const{", r"""
   static void emit(X v) {
     if(v<0) { cout<<'-'; v = -v; }
     if(v>=10)emit(v/10);
     cout<<int(v%10);
   }
   Z solve(Z lift)const{
     cout<<"branch "<<coeff.size()<<'\n';
""")
    code = change(code,"         A[j]=top;F[j]=f;", r"""
         for (X v : {s,ba,be,bm,X(j),X(x[j]),X(right[j]),top,f,Ab,Fb,curv,first,last,cost,debit}) {
           emit(v); cout<<' ';
         }
         cout<<'\n';
         A[j]=top;F[j]=f;""")
    out = work/f"control-cost-{int(base)}-{sha256(code.encode()).hexdigest()[:14]}"
    if not out.exists():
        tmp = work/"control-cost-build"
        tmp.mkdir(exist_ok=True)
        flags = ["-DBASELINE"] if base else []
        subprocess.run(["g++","-std=c++17","-O3","-UNDEBUG",*flags,"-x","c++","-","-o",out],
                       text=True,input=code,check=True,timeout=60,env={**os.environ,"TMPDIR":str(tmp.resolve())})
    return out


def records(pid):
    part,star,rate,rows = list(jobs())[pid]
    base = part=="base"
    source = work/f"profile{pid}"
    assert source.read_text().splitlines() == ["1",*rows]
    with subprocess.Popen([binary(base),work/f"U{int(base)}",source,str(star),str(rate)],
                          stdout=subprocess.PIPE,text=True) as proc:
        for row in rows[2:]:
            for kind in ("ordinary","distinguished"):
                tag,n = next(proc.stdout).split()
                assert tag=="branch"
                data = [tuple(map(int,next(proc.stdout).split())) for _ in range(int(n))]
                assert all(len(entry)==len(NAMES) for entry in data)
                yield pid,kind,data
            result = list(map(int,next(proc.stdout).split()))
            assert result[1]==int(row.split()[0]) and result[3]<=0 and result[4]>=0
        assert not proc.stdout.read()
        assert proc.wait()==0


Q, H = 1 << 90, 1 << 53

BIAS = (0,0,0,0,0,0,0,Q,H,Q,H,Q,Q,Q,Q,0)


def points(row,l,h):
    a,f,b,g,c = row[7:12]
    return ((a,l*f),(b,h*g),(a+b+c,l*g+h*f))


def preflight(rows):
    """Verify every signed slack equals its natural-number counterpart."""
    data = [tuple(x+b for x,b in zip(row,BIAS,strict=True)) for row in rows]
    assert min(map(min,data)) >= 0
    for i,row in enumerate(rows):
        s,l,h,b,j,y,right,a,f,t,g,c,first,last,cost,debit = row
        x = 0 if j==1 else rows[i-1][5]
        assert 0<=x<y<=2000 and s>=1 and right in (0,1)
        m,r,dx = s-1,2000-y,y-x
        A,F,T,G,C,I,J,K,D = data[i][7:]
        signed = [s*(cost-s*first)-m*c,s*(cost-s*last)+m*c,
                  a-t-cost,a-t-cost-r*b*(f-g-debit)]
        biased = [s*K+(s*s-1)*Q-m*C-s*s*I,s*K+m*C+m*m*Q-s*s*J,
                  A+Q-T-K,A+Q+r*b*(G+D)-T-K-r*b*F]
        left = (0,)*16 if j==1 else rows[i-1]
        old = BIAS if j==1 else data[i-1]
        for k,((u,v),(z,w),(U,V),(Z,W),bias) in enumerate(zip(
                points(left,l,h),points(row,l,h),points(old,l,h),points(data[i],l,h),
                (l*H,h*H,(l+h)*H))):
            if k==2 and s==1:
                continue
            signed.extend([z+dx*v-u,z+(r+dx)*v-u-r*w])
            biased.extend([Z+dx*V-U-dx*bias,Z+(r+dx)*V-U-dx*bias-r*W])
            if right:
                signed.append(z+dx*w-u)
                biased.append(Z+dx*W-U-dx*bias)
        assert signed==biased and min(biased)>=0, i
    return data
