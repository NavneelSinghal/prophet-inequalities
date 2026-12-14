"""Tabulate the powers of the grid probabilities used by the window recurrence."""
from time import perf_counter
from window_work import run, change, source, instrument, work

S = 10**9
N = 1000
BITS = 36
R = 1 << BITS
WIDTH = 80


def packed(code, degree=24, extra=0):
    # For k>=degree, the ratio of successive Q moments after multiplying
    # by p is at most g.  Sum (k+1)/(degree+1) * g^(k-degree).
    from fractions import Fraction
    g = Fraction(723,1000)
    assert 1/(1-g)+g/((degree+1)*(1-g)**2) <= 4
    code = change(code, 'Aord=54', 'Aord='+str(degree))
    code = change(code, 'struct Mom{', '''
constexpr int powerbits=36;
constexpr Z scale=1LL<<powerbits;
struct Powers{
 Z dn[Aord+1]{},up[Aord+1]{};
 void set(int p){
  dn[0]=up[0]=scale;
  for(int h=1;h<=Aord;h++){
   dn[h]=dn[h-1]*p/N;
   up[h]=(up[h-1]*p+N-1)/N;
  }
 }
};
struct Mom{''')
    code = change(code, 'int p=j-1;', 'int p=j-1; Powers powers; powers.set(p);')
    code = change(code, 'Z T=0,A=0,C=16000,past=0;', 'Z T=0,A=0,C=0,past=0;')
    end = code.index('   c+=16000;') + len('   c+=16000;')
    start = code.index('   for(int k=Aord;k>=0;k--){')
    code = code[:start]+'''
   X T0=0,A0=0,C0=0;
   for(int k=0;k<=Aord;k++){
    X term=X(q.T[k])*powers.dn[k];
    T0+=term;
    A0+=(k+1)*term;
    C0+=(k==Aord?4:1)*(k+1)*X(q.Q[k])*powers.up[k];
   }
   assert((T0|A0|C0)<(X(1)<<80));
   t=T0>>powerbits;
   a=A0>>powerbits;
   c=((C0+scale-1)>>powerbits)+'''+str(extra)+''';''' + code[end:]
    return code


def table(degree, n=N):
    low = [R]*n
    high = [R]*n
    lo, hi = [], []
    def pack(row):
        return int.from_bytes(b''.join(t.to_bytes(WIDTH//8,'little') for t in row),'little')
    for k in range(degree+1):
        lo.append(pack(low))
        hi.append(pack(high))
        low = [x*p//N for p,x in enumerate(low)]
        high = [(x*p+N-1)//N for p,x in enumerate(high)]
    return lo,hi


def bench(degree, m=4000):
    lo,hi = table(degree)
    # Stress test with varying raw moments of a constant profile.
    # Includes the scalar multiplications, extraction masks, and three sums.
    mask = ((1 << (WIDTH*N))-1)//((1<<WIDTH)-1)
    one = mask*(R-1)
    take = mask*((1<<(WIDTH-BITS))-1)
    clock = perf_counter()
    checksum = 0
    for i in range(1,m+1):
        t = a = c = 0
        z = S
        for k in range(degree+1):
            z = z*i//m
            term = lo[k]*(z//(k+1))
            t += term
            a += term*(k+1)
            c += hi[k]*((z//(k+2))*(4 if k==degree else 1))
        assert max(t,a,c).bit_length()<=WIDTH*N
        checksum ^= (((t>>BITS)&take)+((a>>BITS)&take)+(((c+one)>>BITS)&take)) % 1000000007
    elapsed = perf_counter()-clock
    print('Python packed dot products (synthetic)',m,'x',N,'in',round(elapsed,3),'s',
          'for 150 profiles', round(150*elapsed,1), 'CPU seconds, checksum',checksum)


def summarize(res):
    baseline = [list(map(int,l.split())) for l in (work/'original-f83848dc7c.txt').read_text().splitlines()]
    stats = []
    for i,rs in res.items():
        for r,v in zip(rs,[v for v in baseline if v[0]==i], strict=True):
            assert r[:2]==v[1:3]
            stats.append((i,r[0],r[6]-v[7],r[7],(999598300 if i<7 else 999999115)-r[6]))
    print('worst change in special upper bound',max(t[2] for t in stats),'best',min(t[2] for t in stats),
          'max ordinary',max(t[3] for t in stats),'min slack',min(t[4] for t in stats))
    fails = [t for t in stats if t[3]>0 or t[4]<0]
    print('failed',len(fails),fails[:6])
    if len(stats)<14:
        print(stats)
    return stats
