"""Form quadratic Bernstein bounds for the probability grid from the integer trials."""
from window_checks import window_search
from window_checks.window_integer_k import time_k
from window_work import run,change


def integer_trial(step):
    window_search.time_k = time_k
    code=window_search.trial(step,rounds=6,fine=0,pad=0)
    return code


METHOD=r"""
 struct Data {
   struct Block {int s;double ba,be,bm,fixed;int cap;};
   struct Coeff {double c,d,l;};
   vector<Block> block;
   vector<Coeff> coeff;
   vector<double> x{0};
   vector<int> right{0};
   void push(double u,bool check){x.push_back(u/N);right.push_back(check);}
   double solve(double lift)const{
     vector<double>A(x.size()),F(x.size());
     int idx=0;
     for(auto &b:block){
       if(b.cap<0){A.back()+=b.fixed-b.s*lift;continue;}
       double Aa=0,Ha=0,Am=0,Hm=0;
       double ba=b.ba,bm=b.bm,be=b.be,s=b.s;
       for(int j=1;j<=b.cap;j++){
         const auto &q=coeff[idx++];
         double r=1-x[j],dx=x[j]-x[j-1];
         double cost=s*(.5*(q.c+q.d)-x[j]*lift);
         double debit= r>0 ? q.l*s/r : 0;
         double curv=s==1?0:.5*s*s*(q.d-q.c)/(s-1);
         double Ab=A[j],Fb=F[j];
         double leftA=Aa-dx*Ha,leftD=Aa-Ha*(r+dx);
         double leftMidA=Am-dx*Hm,leftMidD=Am-Hm*(r+dx);
         double top=max(Ab+cost,leftA);
         if(s>1){
           double need=leftMidA-Ab-curv;
           top=max(top,(s*(Ab+cost)+2*(s-1)*need)/(3*s-2));
           double delta=max(0.,need-top);
           curv+=delta;
           cost+=2*(s-1)*delta/s;
         }
         double f=0;
         if(r>0){
           auto upper=[&](double v){
             double y=Fb+debit+(bm>0?(v-Ab-cost)/(r*bm):0.);
             if(ba>0)y=min(y,(v-leftD)/(r*ba));
             if(s>1&&be>0)y=min(y,((v+Ab+curv-leftMidD)/r-ba*Fb)/be);
             return y;
           };
           f=upper(top);
           if(right[j] && (top+dx*ba*f<Aa || (s>1 && top+Ab+curv+dx*(ba*Fb+be*f)<Am))){
             // All upper bounds on F are increasing affine functions of
             // top. Solve each pair against the two extra lower bounds.
             auto fix=[&](double alpha,double beta){
               auto add=[&](double coeff,double target){
                 top=max(top,(target+coeff*beta)/(1+coeff*alpha));
               };
               add(dx*ba,Aa);
               if(s>1)add(dx*be,Am-Ab-curv-dx*ba*Fb);
             };
             if(bm>0)fix(1/(r*bm),(Ab+cost)/(r*bm)-Fb-debit);
             else fix(0,-Fb-debit);
             if(ba>0)fix(1/(r*ba),leftD/(r*ba));
             if(s>1&&be>0)fix(1/(r*be),((leftMidD-Ab-curv)/r+ba*Fb)/be);
             f=upper(top);
           }
           assert(!right[j] || top+dx*ba*f+1.e-2>=Aa);
           assert(!right[j] || s==1 || top+Ab+curv+dx*(ba*Fb+be*f)+1.e-2>=Am);
         }
         assert(top+1.e-2>=Ab+cost && top+1.e-2>=Ab+cost+r*bm*(f-Fb-debit));
         assert(top+1.e-2>=leftA && top-r*ba*f+1.e-2>=leftD);
         assert(s==1 || (top+Ab+curv+1.e-2>=leftMidA &&
           top+Ab+curv-r*(ba*Fb+be*f)+1.e-2>=leftMidD));
         Aa=top; Ha=ba*f;
         Am=top+Ab+curv; Hm=ba*Fb+be*f;
         A[j]=top;F[j]=f;
       }
       for(int j=b.cap+1;j<int(x.size());j++){
         A[j]=Aa-Ha*(x[j]-x[b.cap]); F[j]=F[b.cap];
       }
     }
     return A.back()/M;
   }
 };
 Data prepare(bool special,int step,int num,int power)const{
   Data out;
   vector<int> cuts{0};
   vector<double> B(M+1);
   auto cap=[&](int a){
     Z t=a*(S/M), h=max(dn(150000000,t),lo(dn(277000000,t),S+up(1085000000,t)));
     if(!special)return N-int(max(h,q0)/(S/N));
     if(t<q1)return N;
     return N-int(max(h,(!baseline && q0>=250000000)?dn(450000000,q0):0LL)/(S/N));
   };
   vector<int> knots{0,1,N-1,N};
   for(int a=0;a<M;){
     int e=min((a/step+1)*step,M);
     if(a<q0/(S/M))e=min(e,int(q0/(S/M)));
     if(a<ce(q1,S/M))e=min(e,int(ce(q1,S/M)));
     if(a<b.qs/(S/M))e=min(e,int(b.qs/(S/M)));
     assert(a<e);
     Z w=b.B[a+1]-b.B[a];
     for(int i=a+1;i<e;i++)w=min(w,b.B[i+1]-b.B[i]);
     for(int i=a;i<e;i++)B[i+1]=B[i]+w/double(M*S);
     cuts.push_back(e);
     knots.push_back(cap(a));
     a=e;
   }
   for(int p=1;p<num;p++)knots.push_back(int(round(N*pow(double(p)/num,power))));
   sort(knots.begin(),knots.end());knots.erase(unique(knots.begin(),knots.end()),knots.end());
   for(int k=1;k<int(knots.size());k++){
     int l=knots[k-1],r=knots[k];
     if(r>l+1)out.push(.5*(r+l),true);
     out.push(r,r>l+1);
   }
   for(int k=int(cuts.size())-1;k>=1;k--){
     int a=cuts[k-1],e=cuts[k],s=e-a;
     if(special && e*(S/M)<=q0){
       double v=0;
       for(int i=a;i<e;i++)v+=i*(S/M)<b.qs?prefixCost[i]:base[i*N+N-1];
       out.block.push_back({s,0,0,0,v,-1});
       continue;
     }
     int n=cap(a);
     auto sample=[&](int j)->Data::Coeff{
       if(!j)return {0,0,0};
       int first=a*N+j-1,last=(e-1)*N+j-1;
       Z slope=s==1?0:fl(base[last]-base[first],s-1);
       Z err=rates.surcharge(a,e,j)+base[last]-base[first]-slope*(s-1);
       double x=j/double(N);
       return {double(base[first]+err),double(base[first]+err+slope*(s-1)),grid.fx[last]*x*(1-x)};
     };
     int c=0;
     auto q=sample(0);
     for(int h=1;h<int(knots.size())&&knots[h]<=n;h++){
       int l=knots[h-1],r=knots[h];auto z=sample(r);
       if(r>l+1){
         Data::Coeff mid{-1e30,-1e30,1e30};
         for(int j=l+1;j<r;j++){
           auto u=sample(j);
           double t=(j-l)/double(r-l),a=(1-t)*(1-t),b=t*t,d=2*t*(1-t);
           mid.c=max(mid.c,(u.c-a*q.c-b*z.c)/d);
           mid.d=max(mid.d,(u.d-a*q.d-b*z.d)/d);
           mid.l=min(mid.l,(u.l-a*q.l-b*z.l)/d);
         }
         out.coeff.push_back(mid);c++;
       }
       out.coeff.push_back(z);c++;q=z;
     }
     assert(abs(out.x[c]-n/double(N))<1e-12);
     out.block.push_back({s,B[a],B[e],B[e-1],0,c});
   }
   return out;
 }
"""

RESULT=r"""
   constexpr int step=STEP;
   const Z goal=baseline?999598300:999999115;
   const Z rest=b.base+b.prefix+c.cost;
   cout<<n<<" "<<q0<<" "<<q1;
   for(int num:{NUMS}){
     auto O=path.prepare(false,step,num,POWER);
     auto D=path.prepare(true,step,DNUM?DNUM:num,POWER);
     Z lo=0,hi=O.solve(0)>0?3000000:0;
     while(hi-lo>10){
       Z mid=(lo+hi)/2;
       if(O.solve(mid)>0)lo=mid;else hi=mid;
     }
     if(O.solve(hi)>0){cout<<" "<<O.block.front().cap<<" "<<D.block.front().cap<<" -1 -99999999";continue;}
     Z ub=rest+hi+Z(ceil(D.solve(hi)));
     cout<<" "<<O.block.front().cap<<" "<<D.block.front().cap<<" "<<hi<<" "<<goal-ub;
   }
   cout<<endl;"""

def trial(step,nums,power,dnum=0):
    code='#include <cmath>\n'+integer_trial(step)
    code=change(code,' Z coarse(bool special,int step, Z lift)const{',METHOD+'\n Z coarse(bool special,int step, Z lift)const{')
    a=code.index('   constexpr int step=')
    b=code.index('\n  }',a)
    return code[:a]+RESULT.replace('DNUM',str(dnum)).replace('STEP',str(step)).replace('NUMS',','.join(map(str,nums))).replace('POWER',str(power))+code[b:]
