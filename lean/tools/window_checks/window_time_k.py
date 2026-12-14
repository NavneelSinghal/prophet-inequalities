"""Construct the blockwise kernel estimates used to select the window grid."""
from window_work import change, instrument, source, run
from window_checks.window_shift import bounded_shift
from window_checks.window_pack import packed, summarize


ROW = r"""
 void row(int j){
  constexpr int step=BLOCK_LEN;
  int p=j-1;
  Powers powers; powers.set(p);
  double b0=double(p)/N;
  auto P=[&](int i){return double(b.PR[i])/(2*M*S);};
  auto H=[&](int i){return double(b.D[i])/(M*S);};
  auto L=[&](int i){return double(b.L[i])/S;};
  auto R=[&](int i){return 1/L(i);};
  struct Moments {double T,A,C,B;};
  auto get=[&](int v){
   assert(p*b.PR[v]<=Z(2*M)*N*g);
   full++;
   auto &q=mom[v];
   X T0=0,A0=0,C0=0,B0=0;
   for(int k=0;k<=Aord;k++){
    X term=X(q.T[k])*powers.dn[k];
    T0+=term;
    A0+=(k+1)*term;
    B0+=(k+1)*(k+2)/2*term;
    C0+=(k==Aord?4:1)*(k+1)*X(q.Q[k])*powers.up[k];
   }
   constexpr double scale0=double(S)*scale;
   return Moments{double(T0)/scale0,double(A0)/scale0,double(C0)/scale0,double(B0)/scale0};
  };
  int lo=0;
  Moments ml=get(lo);
  double past=0;
  for(int m=0;m<M;m+=step){
   int end=min(m+step,M);
   double te=double(end)/M;
   assert(ml.T <= (m+1.)/M+1.e-12);
   double predicted=P(lo)+(te-ml.T)/(R(lo)+b0*ml.A);
   int high=lo+1;
   while(high<M && P(high)<predicted) ++high;
   Moments mh=get(high);
   while(high<M && mh.T<te){
    ++high;
    mh=get(high);
   }
   double dq=P(high)-P(lo);
   // Cellwise in q=integral L, H and R=1/L are convex, L concave.
   // Their upper and lower secant errors can be shared across all p.
   double errR=0,errH=0,errL=0;
   for(int x=lo+1;x<high;x++){
    double u=(P(x)-P(lo))/dq;
    errR=max(errR,R(x)-(R(lo)+u*(R(high)-R(lo))));
    errH=max(errH,H(x)-(H(lo)+u*(H(high)-H(lo))));
    errL=max(errL,L(lo)+u*(L(high)-L(lo))-L(x));
   }
   double r0=R(lo)+errR,r1=R(high)+errR;
   double h0=H(lo)+errH,h1=H(high)+errH;
   // T and A lower tangents expressed in q.
   double t0=ml.T, dt=dq*(R(lo)+b0*ml.A);
   double a0=ml.A, da=dq*(R(lo)+2*b0*ml.B);
   double d0=r0+b0*a0, d1=r1+b0*(a0+da);
   assert(d0>0 && d1>=d0 && h0>=0 && h1>=h0 && dt>0);
   double k0=max(past,(r0*h0+b0*ml.C)/d0);
   double k1=max(k0,(r1*h1+b0*mh.C)/d1);
   double extra=max(0.,((d1-d0)*(k1-k0)-(h1-h0)*(r1-r0))/(4*d0));
   auto upper=[&](double u){return k0+extra+u*(k1-k0);};
   for(int z=m;z<end;z++){
    double u=((z+1.)/M-t0)/dt;
    assert(u>=-1.e-8);
    Ktop[z*N+j-1]=Z(ceil(S*upper(u)));
    fx[z*N+j-1]=Z(floor(S*(L(lo)-errL+u*(L(high)-L(lo)))));
   }
   if(end==M)break;
   int next=high;
   Moments ne=mh;
   double ue=(te-t0)/dt;
   while(next>lo && ((P(next)-P(lo))/dq > ue || ne.T>te)){
    --next;
    ne=get(next);
   }
   assert(next>=lo && next<M);
   // Prefix at the next Y anchor, not at the next time endpoint.
   past=upper((P(next)-P(lo))/dq);
   lo=next;
   ml=ne;
  }
 }
"""


def time_index():
    """Work directly in Y. Estimate T and A chord errors by curvature.
    Use q only to interpolate C from its endpoint upper bounds.
    """
    s=ROW.replace('double u=(P(x)-P(lo))/dq;', 'double u=double(x-lo)/(high-lo);')
    s=s.replace('double t0=ml.T, dt=dq*(R(lo)+b0*ml.A);','''
   double dy=double(high-lo)/M;
   double r=1-b0*P(high),lambda=b0*L(lo);
   // Upper B=integral zeta^-3 and E=integral zeta^-4 via D(y)<=D(0)(1-y/Y).
   double B=double(high)/M*(1+r)/(2*r*r);
   double E=double(high)/M*(1+r+r*r)/(3*r*r*r);
   double tError=lambda*(1+2*lambda*B)*dy*dy/8;
   double aError=2*lambda*(1+3*lambda*E)*dy*dy/8;
   double t0=ml.T-tError, dt=mh.T-ml.T;
   // q(Y) is above its chord by at most dy*(L_old-L_new)/4.
   double errC=max(0.,mh.C-ml.C)*dy*(L(lo)-L(high))/(4*dq);
''')
    s=s.replace('double a0=ml.A, da=dq*(R(lo)+2*b0*ml.B);','double a0=ml.A-aError, da=mh.A-ml.A;')
    s=s.replace('b0*ml.C)/d0','b0*(ml.C+errC))/d0').replace('b0*mh.C)/d1','b0*(mh.C+errC))/d1')
    s=s.replace('(P(next)-P(lo))/dq','double(next-lo)/(high-lo)')
    s=s.replace('Cellwise in q=integral L','Cellwise in Y').replace('T and A lower tangents expressed in q','Lower T and A secants minus curvature errors')
    return s


def time_k(code, step=8, fine=4, variable='y'):
    start=code.index(' void row(int j){')
    end=code.index('\n};\nstruct Charge',start)
    assert 0<step<=4000 and 0<=fine<=1000
    direct=code[start:end].replace('void row(', 'void fine(')
    block=(ROW if variable=='q' else time_index()).replace('BLOCK_LEN',str(step))
    block=change(block,'void row(int j){',f'void row(int j){{if(j<={fine}){{fine(j); return;}}')
    return '#include <cmath>\n'+code[:start]+direct+block+code[end:]
