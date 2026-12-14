"""Integer recurrence with three Bernstein control values per time block.

The probability grid stays unchanged. A dense C++ oracle supplies the
charge majorant for now. This tests the recurrence in isolation.
"""
from window_work import change, source, run
from window_checks.window_time import fast

METHOD = r"""
 const KGrid& grid;
 static X divlow(X a,X c){
   assert(c>0);
   return a/c-(a%c<0);
 }
 Z coarse(bool special,int step, Z lift)const{
   // Scales for A and F are N*U and U respectively. B is unscaled.
   constexpr X U=X(1)<<43;
   constexpr X unit=N*U;
   vector<X> A(N+1),F(N+1);
   vector<Z> B(M+1);
   vector<int> cuts{0};
   for(int a=0;a<M;){
     int e=min(a+step,M);
     if(a<q0/(S/M))e=min(e,int(q0/(S/M)));
     if(a<ce(q1,S/M))e=min(e,int(ce(q1,S/M)));
     if(a<b.qs/(S/M))e=min(e,int(b.qs/(S/M)));
     assert(a<e);
     Z w=b.B[a+1]-b.B[a];
     for(int i=a+1;i<e;i++)w=min(w,b.B[i+1]-b.B[i]);
     for(int i=a;i<e;i++)B[i+1]=B[i]+w;
     cuts.push_back(e);
     a=e;
   }
   for(int k=int(cuts.size())-1;k>=1;k--){
     int a=cuts[k-1],e=cuts[k],s=e-a;
     if(special && e*(S/M)<=q0){
       for(int i=a;i<e;i++)A[N]+=unit*((i*(S/M)<b.qs?prefixCost[i]:base[i*N+N-1])-lift);
       continue;
     }
     Z t=a*(S/M), h=max(dn(150000000,t),lo(dn(277000000,t),S+up(1085000000,t)));
     int cap;
     if(!special)cap=N-int(max(h,q0)/(S/N));
     else if(t<q1)cap=N;
     else cap=N-int(max(h,(!baseline && q0>=250000000)?dn(450000000,q0):0LL)/(S/N));
     X Aa=0,Ha=0,Am=0,Hm=0;
     for(int j=1;j<=cap;j++){
       int r=N-j;
       int first=a*N+j-1,last=(e-1)*N+j-1;
       Z slope=s==1?0:fl(base[last]-base[first],s-1);
       Z c0=base[first];
       Z L=grid.fx[first];
       for(int i=a+1;i<e;i++){
         c0=max(c0,base[i*N+j-1]-slope*(i-a));
         L=min(L,grid.fx[i*N+j-1]);
       }
       X cost=unit*s*c0-unit*s*X(lift)*j/N+unit*s*(s-1)*slope/2;
       X debit=U*L*j*s/(X(N)*M*S);
       X curv=unit*s*s*slope/2;
       X Ab=A[j],Fb=F[j];
       X leftA=Aa-Ha,leftD=Aa-Ha*(r+1);
       X leftMidA=Am-Hm,leftMidD=Am-Hm*(r+1);
       X top=max(Ab+cost,leftA);
       if(s>1){
         X need=leftMidA-Ab-curv;
         top=max(top,-divlow(-s*(Ab+cost)-2*(s-1)*need,3*s-2));
         X delta=max(X(0),need-top);
         curv+=delta;
         cost-=divlow(-2*(s-1)*delta,s);
       }
       X f=0;
       if(j<N){
         f=Fb+debit+(B[e-1]>0?divlow(top-Ab-cost,X(r)*B[e-1]):0);
         if(B[a]>0)f=min(f,divlow(top-leftD,X(r)*B[a]));
         if(s>1 && B[e]>0)f=min(f,divlow(top+Ab+curv-leftMidD-X(r)*B[a]*Fb,X(r)*B[e]));
       }
       Aa=top; Ha=B[a]*f;
       Am=top+Ab+curv; Hm=B[a]*Fb+B[e]*f;
       assert(Aa>=leftA && Aa-r*Ha>=leftD);
       if(s>1)assert(Am>=leftMidA && Am-r*Hm>=leftMidD);
       assert(top>=Ab+cost && top>=Ab+cost+X(r)*B[e-1]*(f-Fb-debit));
       A[j]=top;F[j]=f;
     }
     for(int j=cap+1;j<=N;j++){
       A[j]=Aa-Ha*(j-cap); F[j]=F[cap];
     }
   }
   return -divlow(-A[N],unit);
 }
"""


def blocks(code,steps, lifts=(0,)):
    code = change(code,'q0(loq),q1(hiq){','q0(loq),q1(hiq),grid(k){')
    code = change(code,' Z solve(bool special)const{',METHOD+'\n Z solve(bool special)const{')
    a = code.index('   assert(path.solve(false)<=0);')
    b = code.index('\n  }',a)
    code = code[:a]+"""
   Z stdcost=path.solve(false);
   Z stdD=path.solve(true);
   Z dv=ce(stdD,M);
   Z ub=b.base+b.prefix+c.cost+dv;
   cout<<n<<" "<<q0<<" "<<q1<<" "<<b.base<<" "<<b.prefix<<" "<<c.cost<<" "<<dv<<" "<<ub<<" "<<stdcost;
   for(int step: {STEPS}){
    for(Z lift: {LIFTS}){
     Z ord=path.coarse(false,step,lift);
     Z d=path.coarse(true,step,lift);
     cout<<" "<<ord<<" "<<(ce(d,M)-dv+lift);
    }
   }
   cout<<endl;""".replace('STEPS',','.join(map(str,steps))).replace('LIFTS',','.join(map(str,lifts)))+code[b:]
    return code


def improved(code, rounds):
    if not rounds:
        return code
    # Keep K, paths, and comparisons fixed. Only tighten the starting U.
    # Repair any slopes violating monotonicity of Z after the profile change.
    from window_work import work,write
    header = ''
    for i,k in enumerate(['sharp','base']):
        path=work/f'U{i}r{rounds}'
        if not path.exists():
            from window_initial import polygon
            write(path,' '.join(map(str,polygon(k,rounds)[0])))
        header += 'constexpr long long up'+str(i)+'[]={'+','.join(path.read_text().split())+'};\n'
    code = change(code,'assert(P.envelope(-1,S,true));',
                  'for(int j=0;j<=H;j++)P.U[j]=10*(baseline?up1[j]:up0[j]);assert(P.envelope(-1,S,true));')
    code = change(code, '   c.finish();','''
   for(int j=0;j<K;j++){
    for(int h=j*M/K;h<=(int)((j+1)*M-1)/K;h++)
     c.v[j+1]=max(c.v[j+1],c.v[j]-b.W[h]/K);
   }
   c.finish();''')
    return header+code


def show(res):
    for i,rs in res.items():
        for r in rs:
            print(i,r[0],(999598300 if i<7 else 999999115)-r[6],r[7],*r[8:])
