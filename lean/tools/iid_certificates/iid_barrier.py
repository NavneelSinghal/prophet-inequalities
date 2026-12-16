"""Integer differential inequalities for the IID online upper bound.

Taylor coefficients and Newton centers are only proposals. Acceptance
checks two polynomial residuals on the entire step, with a different
auxiliary polynomial for each inverse quantile. All coefficients are low
degree first. For normalized time t in [0,1] the sign of a rounding error
is preserved by t^i. No floating point value enters an acceptance test.
"""
from collections import Counter
from fractions import Fraction
from itertools import zip_longest
from math import factorial
from time import perf_counter
from iid_certificates.iid_upper_work import certificate_program

S=10**48*2**40*factorial(68)
ONE=[S]
ZERO=[0]


def fixed(x):
    v=S*x
    assert int(v)==v
    return int(v)


def add(a,b):
    return [x+y for x,y in zip_longest(a,b,fillvalue=0)]


def sub(a,b):
    return [x-y for x,y in zip_longest(a,b,fillvalue=0)]


def high(p):
    z=0
    for v in reversed(p):
        z=v+max(z,0)
    return z


def low(p):
    return -high([-v for v in p])


def derivative(p):
    return [j*p[j] for j in range(1,len(p))]


def mul(p,q,sign=1,cut=0):
    global count
    raw=[0]*(len(p)+len(q)-1)
    count+=len(p)*len(q)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            raw[i+j]+=x*y
    if cut and len(raw)>cut+1:
        raw[cut]=high(raw[cut:]) if sign>0 else low(raw[cut:])
        raw=raw[:cut+1]
    return [-((-x)//S) for x in raw] if sign>0 else [x//S for x in raw]


def compose(p,z,sign,order):
    # z is nonnegative, so a one-sided estimate propagates through Horner.
    a=[p[-1]]
    for v in reversed(p[:-1]):
        a=mul(z,a,sign,order)
        a[0]+=v
    return a


def coefficients():
    program,q=certificate_program()
    env={'quantile':q}
    # Keep the inverse proposals from the IID verifier's series computation.
    program=program.replace('    return (V_star, U_star)\n',
                            '    return V_star,U_star,gv,gu\n')
    exec(program,env)
    global Q,A,mass,d,B,lam,unit,target
    Q=[[fixed(x) for x in row] for row in env['quantile_pieces']]
    A=[[0]+[v//(j+1) for j,v in enumerate(row)] for row in Q]
    assert all(v%(j+1)==0 for row in Q for j,v in enumerate(row))
    e=env['edges']
    mass=[fixed((y-x)*env['rate_exact']) for x,y in zip(e,e[1:])]
    d,lam=map(fixed,(env['d_exact'],env['rate_exact']))
    B=fixed(1+env['rate_exact']*env['mean_reward'])
    unit=S//env['SCALE']
    target=fixed(env['ONLINE_UPPER'])
    return env


def bound_gain(T,Y,Z,order):
    # The upper support is integral_z^1 (T Q-Y) plus a single
    # displacement error. At 0 or 1 only one side needs a test.
    total=[0]
    assert low(T)>=0 and len(Z)==3
    for j,z in enumerate(Z):
        assert low(z)>=0 and high(z)<=S
        if z==ZERO:
            err=max(0,high(sub(Y,mul(T,[Q[j][0]],-1))))
            tail=sub(mul(T,[sum(A[j])]),Y)
        elif z==ONE:
            err=max(0,high(sub(mul(T,[sum(Q[j])]),Y)))
            tail=[0]
        else:
            qp=compose(Q[j],z,1,order)
            qm=compose(Q[j],z,-1,order)
            al=compose(A[j],z,-1,order)
            err=max(0,high(sub(mul(T,qp),Y)),high(sub(Y,mul(T,qm,-1))))
            tail=add(mul(T,sub([sum(A[j])],al)),mul(Y,sub(z,ONE)))
        tail[0]+=err
        total=add(total,mul([mass[j]],tail))
    return total


def residual(a,h,v,w,V,W,X,Y,order):
    # Both curves start at the incoming bounds. Adding a nonnegative
    # multiple of t only decreases their own continuation gains.
    global count
    count=0
    assert h>0 and 0<=a<a+h<=S and V[0]==v and W[0]==w
    t=[a,h]
    gain=add(ONE,bound_gain(ONE,V,X,order))
    RV=sub(mul([h],gain),derivative(V))
    dv=max(0,high(RV))
    V=add(V,[0,dv])
    pending=add(t,bound_gain(t,W,Y,order))
    RW=[sub(mul([h],add(pending,m)),derivative(W)) for m in ([d],V)]
    dw=max([0]+[high(r) for r in RW])
    W=add(W,[0,dw])
    # A very loose supersolution can have no upward correction at all.
    # Limit the excess slope as well when selecting the mesh.
    excess=max(-low(RV),-max(map(low,RW)))
    return sum(V),sum(W),dv,dw,count,excess


def proposal(env,a,h,v,w,n):
    if a==0:
        V=[0,h*B//S]
        W=[0,h*d//S]
        for j in range(1,n):
            V.append(-h*lam*V[j]//(S*S*(j+1)))
            W.append(h*((B*h if j==1 else 0)-lam*W[j])//(S*S*(j+1)))
        return V,W,[ZERO]*3,[ZERO]*3
    def from_int(x):
        return env['interval'](Fraction(x,S))
    def mid(x):
        return (x.lo+x.hi)*unit//2
    def scale(p):
        return [mid(x)*h**j//S**j for j,x in enumerate(p[:n+1])]
    def inverse(g,y):
        if g.i==-1:
            return [ZERO]*3
        if g.i==-2:
            return [ONE]*3
        z=scale(g.rank)
        if low(z)<0 or high(z)>S:
            z=ZERO if z[0]<S//2 else ONE
        return [ONE if i<g.i else z if i==g.i else ZERO for i in range(3)]
    try:
        vs,us,gv,gu=env['solution_coefficients'](from_int(a),from_int(v),
                                                   env['interval'](Fraction(w,a)),n+2)
        V=scale(vs)
        U=scale(us)
        W=add([x*a//S for x in U],[0]+[x*h//S for x in U])
        W[0],V[0]=w,v
        return V,W,inverse(gv,V),inverse(gu,W)
    except ArithmeticError:
        # At a knot use only the endpoint cuts and refine as needed.
        def step(z):
            return [ONE if z>sum(q) else ZERO for q in Q]
        return [v,0],[w,0],step(v),step(w*S//a)


def run(n,order,power,verbose=False,save=None):
    rows=[]
    env=coefficients()
    threshold=S//(10**power)
    accepted=Counter()
    start=perf_counter()
    def visit(a,h,v,w,dep):
        co=proposal(env,a,h,v,w,n)
        # Drop coefficients too small to affect the mesh choice. All tests
        # use the resulting polynomials, including on crossing intervals.
        def trim(p):
            k=len(p)
            while k>1 and abs(p[k-1])<=threshold//10000:
                k-=1
            return p[:k]
        co=(trim(co[0]),trim(co[1]),list(map(trim,co[2])),list(map(trim,co[3])))
        V,W,dv,dw,work,excess=residual(a,h,v,w,*co,order)
        if max(dv,dw,excess)<=threshold:
            rows.append([a,h,v,w,V,W,work,*co])
            accepted[dep]+=1
            accepted['work']+=work
            accepted['dv']+=dv
            accepted['dw']+=dw
            accepted['steps']+=1
            accepted['inverse']+=sum(len(p)>1 for p in co[2]+co[3])
            if verbose and accepted['steps']%100==0:
                print(accepted['steps'],float(Fraction(a,S)),dep,work,flush=True)
            return V,W
        if dep>=88 or h%2:
            raise RuntimeError((dep,float(Fraction(a,S)),float(Fraction(max(dv,dw),S))))
        v1,w1=visit(a,h//2,v,w,dep+1)
        return visit(a+h//2,h//2,v1,w1,dep+1)
    v,w=visit(0,S,0,0,0)
    print('degree',n,'cut',order,'budget exponent',power,'passed',w<=target,
          'steps',accepted['steps'],'inverses',accepted['inverse'],'products',accepted['work'],
          'slack',float(Fraction(target-w,S)),'seconds',round(perf_counter()-start,2),flush=True)
    print('residual corrections',float(Fraction(accepted['dv'],S)),
          float(Fraction(accepted['dw'],S)),'depths',sorted((k,v) for k,v in accepted.items() if isinstance(k,int)))
    assert w<=target
    if save:
        import json
        with open(save,"x") as f:
            json.dump(rows,f,separators=(",",":"))
    return rows
