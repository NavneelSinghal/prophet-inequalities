"""Group the time grid into blocks and bound the affine charges at their endpoints."""
from window_work import change, source, run
from window_checks.window_pack import packed
from window_checks.window_shift import bounded_shift

METHOD = r"""
 const KGrid& grid;
 double coarse(bool special,int step, double lift)const{
   // A(i,x)-B(i)*(r-x)*F(i,x). Units for B are sum of b before dividing
   // by M. Units for F include the compensating factor 1/M.
   vector<double> A(N+1),F(N+1),B(M+1);
   vector<int> cuts{0};
   for(int a=0;a<M;){
     int e=min(a+step,M);
     // Keep the forcing condition and changes in the cap exact.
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
       for(int i=a;i<e;i++)A[N]+=(i*(S/M)<b.qs?prefixCost[i]:base[i*N+N-1])-lift;
       continue;
     }
     Z t=a*(S/M), h=max(dn(150000000,t),lo(dn(277000000,t),S+up(1085000000,t)));
     int cap;
     if(!special)cap=N-int(max(h,q0)/(S/N));
     else if(t<q1)cap=N;
     else cap=N-int(max(h,(!baseline && q0>=250000000)?dn(450000000,q0):0LL)/(S/N));
     double Aa=0,Ha=0,Am=0,Hm=0;
     for(int j=1;j<=cap;j++){
       double x=j/double(N),r=1.-x;
       int first=a*N+j-1,last=(e-1)*N+j-1;
       double slope=s==1?0.:(base[last]-base[first])/double(s-1);
       double c0=base[first];
       Z L=grid.fx[first];
       for(int i=a+1;i<e;i++){
         c0=max(c0,base[i*N+j-1]-slope*(i-a));
         L=min(L,grid.fx[i*N+j-1]);
       }
       double cost=s*(c0-lift*x+.5*(s-1)*slope);
       double debit=x*double(L)*s/(M*double(S));
       // Bernstein control at theta=1/2 for twice the affine-in-r function.
       double curv=.5*s*s*slope;
       double Ab=A[j],Fb=F[j];
       double leftA=Aa-Ha/N,leftD=Aa-Ha*(r+1./N);
       double leftMidA=Am-Hm/N,leftMidD=Am-Hm*(r+1./N);
       double top=max(Ab+cost,leftA);
       if(s>1)top=max(top,leftMidA-Ab-curv);
       double f=0;
       if(j<N){
         f=Fb+debit+(B[e-1]>0?(top-Ab-cost)/(r*B[e-1]):0.);
         if(B[a]>0)f=min(f,(top-leftD)/(r*B[a]));
         if(s>1 && B[e]>0)f=min(f,((top+Ab+curv-leftMidD)/r-B[a]*Fb)/B[e]);
       }
       Aa=top; Ha=B[a]*f;
       Am=top+Ab+curv; Hm=B[a]*Fb+B[e]*f;
       A[j]=top;F[j]=f;
     }
     for(int j=cap+1;j<=N;j++){
       A[j]=Aa-Ha*(j-cap)/N; F[j]=F[cap];
     }
   }
   return A[N];
 }
"""


def coarse(code, steps, lift):
    code = '#include <cmath>\n'+code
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
    Z lift=LIFT;
    double ord=path.coarse(false,step,lift);
    double d=path.coarse(true,step,lift);
    cout<<" "<<Z(ceil(ord/M))<<" "<<Z(ceil((d-stdD)/M+lift));
   }
   cout<<endl;""".replace('STEPS',','.join(map(str,steps))).replace('LIFT',str(lift))+code[b:]
    return code


def fast():
    return bounded_shift(packed(source('verify.cpp')),order=24)
