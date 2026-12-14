"""Check the three price inequalities for both window recurrences."""
from collections import Counter

from window_checks.window_kernel_table import rectangles, Q
from window_checks.window_control_row import blocks, records
from window_checks.window_quote import ROWS, tables


def slack(z, bill, q, i):
    """Control i = 0 (left), 1 (middle), or 2 (right). Bill is signed."""
    a,e,l,r=z[:4]
    k,s,d=z[16+3*i:19+3*i]
    first,last,_,debit=bill[12:]
    assert bill[0]==e-a and bill[5]==[2*l,l+r,2*r][i]
    if i==1:
        extra=q.low*a*(r-l)**2*(1<<26)//16000000000
        shift=4000*(1<<24)*extra
        f=(1<<51)*(q.q0+q.q1)+shift
        g=(1<<51)*(q.z0+q.z1)+shift
    else:
        f=(1<<52)*(q.q0 if i==0 else q.q1)
        g=(1<<52)*(q.z0 if i==0 else q.z1)
    yield 'first',256*first+f-4000*k*10**9
    yield 'last',256*last+g-(4000*k+s*(e-a-1))*10**9
    if bill[5]!=2000:
        yield 'credit',(e-a)*(d-4*Q)-256*(2000-bill[5])*debit


def check(pid):
    cells,_,refs=rectangles(pid)
    counts,zeros,negative=Counter(),Counter(),Counter()
    minimum={}
    runs=[(i,d) for i,p in enumerate(ROWS) if p==pid for d in (False,True)]
    for (rid,special),(_,branch,data) in zip(runs,records(pid),strict=True):
        assert (branch=='distinguished')==special
        T=tables(rid)
        e=4000
        for group in blocks(data):
            a=e-group[0][0]
            j=len(group)-1
            while j>=0:
                x,right=group[j][5:7]
                assert x%2==0 and right in (0,1)
                z=cells[refs[rid,special][a,x//2]]
                l,r=z[2:4]
                assert z[:2]==[a,e] and x==2*r
                if right:
                    assert j>=2 and group[j-1][6]==1
                q=T.pair(a,e,l,r)
                counts['triple' if right else 'single']+=1
                for c in ([0,1,2] if right else [2]):
                    bill=group[j+c-2]
                    if bill[5]==2000:counts['skipCredit']+=1
                    for key,v in slack(z,bill,q,c):
                        counts[key]+=1
                        if v==0:zeros[key]+=1
                        if v<0:negative[key]+=1
                        if key not in minimum or minimum[key][0]>v:
                            minimum[key]=(v,rid,branch,a,e,l,r,c)
                j-=1+right
            e=a
    print(pid,'tests',dict(counts),'zero',dict(zeros),'negative',dict(negative),flush=True)
    for k,v in minimum.items():print(k,'minimum, row, branch, a e l r, control',*v,flush=True)
    return not negative
