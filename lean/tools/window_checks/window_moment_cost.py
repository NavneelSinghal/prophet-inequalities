"""Extract the moment recurrence for all 4,000 cells of a profile and pack the columns."""
import subprocess
from window_checks.window_strip_dp import dp
from window_work import change, compile_cpp, jobs, source, work, write


def sample(profile=2):
    code = change(dp([[0]*10]), '  normalized=out;', """
  cout<<x<<" "<<y<<" "<<b.L[i-1]+3*b.L[i]<<" "<<b.D[i-1]+b.D[i];
  for(int h=0;h<=Aord;h++)
    cout<<" "<<out.T[h]<<" "<<out.Q[h]<<" "<<q.T[h]<<" "<<q.Q[h];
  cout<<"\\n";
  normalized=out;""")
    code = code[:code.index('BW::cache.clear();BW::prefixes.clear();')]+ ' return 0; }}'
    name, q, rate, rows = list(jobs())[profile]
    base = name == 'base'
    binary = compile_cpp(code, 'moment-cost-data', base)
    initial = work / f'U{int(base)}'
    if not initial.exists():
        if base:
            program = compile_cpp(source('initial.cpp'), 'initial', True)
            write(initial, subprocess.check_output([program], text=True))
        else:
            write(initial, source('initial.txt'))
    path = work / f'profile{profile}'
    write(path, '1\n'+'\n'.join(rows)+'\n')
    data = subprocess.check_output([binary, initial, path, str(q), str(rate)], text=True)
    rows = [(0,)*6]
    for row in data.splitlines():
        a = list(map(int,row.split()))
        assert len(a) == 104
        rows.append((*a[:4], pack([z for k,z in enumerate(a[4:]) if k%4 < 2],48),
                     pack([z for k,z in enumerate(a[4:]) if k%4 >= 2],40)))
    assert len(rows)==4001
    return rows


def pack(values,width):
    assert all(0 <= z < 1<<width for z in values)
    return sum(z<<(width*k) for k,z in enumerate(values))


V=10**12


def read(n,i,b):return n>>(b*i)&((1<<b)-1)


def verify(row,prev):
    x,y,m,ds,z,r=row
    d=y-x
    mid=left=lo=hi=V
    a=[V,0,0,0,0]
    for h in range(25):
        dot=sum(k*(read(prev,2*j,48)+(read(prev,2*j+1,48)<<96)+(1<<192))
                for i,k in enumerate(a) if (j:=h-i)>=0)
        rest=V-(dot>>192)
        assert 0<=rest<=V
        t=read(dot,0,96)//V+mid//4000
        q=-(-(read(dot,1,96)+rest*read(prev,1,48))//V)-(-left*ds//((4 if h else 2)*10**9*4000**2))
        assert [read(z,2*h+i,48) for i in [0,1]]==[t,q]
        assert [read(r,2*h+i,40) for i in [0,1]]==[t*lo//10**15,-(-q*hi//10**15)]
        a=[(k*x+w*d)//y for k,w in zip(a,[0]+a)]
        mid,left,lo,hi=mid*m//(4*y),-(-left*d//y),lo*y//(8*V),-(-hi*y//(8*V))
