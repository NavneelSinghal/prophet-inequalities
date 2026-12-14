"""Compute directed integer bounds for the window kernel on a time block."""
from window_work import run


ROW = r"""
 void row(int j){
  constexpr int step=BLOCK_LEN;
  if(j<=FINE_COUNT){fine(j);return;}
  int p=j-1;
  Powers powers; powers.set(p);
  struct Moments {Z T,A,C;};
  auto feasibleIndex=[&](int i){return p*b.PR[i]<=Z(2*M)*N*g;};
  auto get=[&](int v){
   assert(feasibleIndex(v));
   const auto &q=mom[v];
   X T0=0,A0=0,C0=0;
   for(int k=0;k<=Aord;k++){
    X term=X(q.T[k])*powers.dn[k];
    T0+=term;
    A0+=(k+1)*term;
    C0+=(k==Aord?4:1)*(k+1)*X(q.Q[k])*powers.up[k];
   }
   assert((T0|A0|C0)<(X(1)<<80));
   return Moments{fl(T0,scale),fl(A0,scale),ce(C0,scale)};
  };
  auto R=[&](int i){return hi(S,b.L[i]);};
  int left=0;
  Moments ml=get(left);
  Z past=0;
  for(int m=0;m<M;m+=step){
   int end=min(m+step,M);
   Z te=end*(S/M);
   assert(ml.T<=m*(S/M));
   // Find two mesh anchors. The initial guess is a Newton step.
   // Only the final anchor inequalities matter, never monotonicity of
   // rounded T values. Binary search is a fallback if the guess misses.
   Z slope=S+fl(X(p)*ml.A*b.L[left],N*S);
   int guess=min(Z(M),left+ce(X(te-ml.T)*M,slope));
   assert(guess>left);
   int next=left,right=M;
   Moments mn=ml;
   auto tryIndex=[&](int i){
    if(!feasibleIndex(i)){right=i;return;}
    auto q=get(i);
    if(q.T>=te || i==M){right=i;return;}
    next=i;mn=q;
   };
   tryIndex(guess);
   if(next+1<right)tryIndex(guess==right?right-1:next+1);
   while(next+1<right)tryIndex((next+right)/2);
   Moments mr=get(right);
   assert(right==M || mr.T>=te);
   if(right<M && mr.T==te){next=right;mn=mr;}
   assert(next>=left && next<=right && mn.T<=te);

   // Profile-only bounds. In each individual Y cell, H and L are affine,
   // R=1/L is convex. This check is shared for equal pairs of anchors.
   int n=right-left;
   Z errR=0,errH=0,errL=0;
   Z Rl=R(left),Rr=R(right),Hl=b.J[left],Hr=b.J[right];
   Z Ll=b.L[left],Lr=b.L[right];
   for(int x=left+1;x<right;x++){
    int u=x-left;
    errR=max(errR,R(x)-Rl-fl(X(u)*(Rr-Rl),n));
    errH=max(errH,b.J[x]-Hl-fl(X(u)*(Hr-Hl),n));
    errL=max(errL,Ll+ce(X(u)*(Lr-Ll),n)-b.L[x]);
   }
   Z r0=Rl+errR,r1=Rr+errR;
   Z h0=Hl+errH,h1=Hr+errH;

   // q(Y)=integral of L. Let v bound 1/(1-p*q(right)/N).
   // B and E bound the integrals of the inverse third and fourth powers
   // of zeta. Use D(y)<=D(0)*(1-y/Y) by antitonicity of L.
   Z v=hi(S,S-ce(X(p)*b.PR[right],2*M*N));
   Z v2=up(v,v),v3=up(v,v2);
   Z B=ce(X(right)*(v+v2),2*M);
   Z E=ce(X(right)*(v+v2+v3),3*M);
   Z lambda=ce(X(p)*Ll,N);
   // Upper second derivative bounds times the squared Y width over 8.
   Z terr=ce(X(lambda)*(S+2*up(lambda,B))*n*n,8*S*M*M);
   Z aerr=ce(2*X(lambda)*(S+3*up(lambda,E))*n*n,8*S*M*M);
   // C is convex in q. The normalized q-coordinate exceeds the normalized
   // Y-coordinate by at most DeltaY * (Ll-Lr)/(4 * Deltaq).
   Z cerr0=ce(X(max(0LL,mr.C-ml.C))*n*(Ll-Lr),2*(b.PR[right]-b.PR[left]));

   // D=R+(p/N)*A has scale N*S. RH+(p/N)*C has scale N*S^2.
   Z d0=N*r0+p*(ml.A-aerr),d1=N*r1+p*(mr.A-aerr);
   Z t0=ml.T-terr,dt=mr.T-ml.T;
   assert(d0>0 && d1>=d0 && h0>=0 && h1>=h0 && dt>0);
   Z k0=max(past,ce(X(N)*r0*h0+X(p)*S*(ml.C+cerr0),d0));
   Z k1=max(k0,ce(X(N)*r1*h1+X(p)*S*(mr.C+cerr0),d1));
   // The discrepancy between the chord and the ratio is bounded by
   // z(1-z) times the following cross product divided by D(z).
   X diff=X(d1-d0)*(k1-k0)-X(N)*(h1-h0)*(r1-r0);
   Z intercept=k0+ce(max(X(0),diff),4*d0);
   auto upper=[&](Z t){return intercept+ce(X(t-t0)*(k1-k0),dt);};
   auto lower=[&](Z t){return Ll-errL+fl(X(t-t0)*(Lr-Ll),dt);};
   // Round a common slope and fit outward at the two time endpoints.
   Z tb=(m+1)*(S/M);
   Z ki=upper(tb),kf=upper(te),li=lower(tb),lf=lower(te);
   int len=end-m-1;
   Z dk=len?fl(kf-ki+len/2,len):0;
   Z dl=len?fl(lf-li+len/2,len):0;
   ki=max(ki,kf-dk*len);
   li=min(li,lf-dl*len);
   assert(ki>=0 && dk>=0 && dl<=0 && li+dl*len>=0);
   // Emit the sequences for the original interface only.
   for(int z=m;z<end;z++){
    Ktop[z*N+j-1]=ki+(z-m)*dk;
    fx[z*N+j-1]=li+(z-m)*dl;
   }
   // The prefix envelope is evaluated at the next Y anchor.
   past=intercept+ce(X(next-left)*(k1-k0),n);
   left=next;ml=mn;
  }
 }
"""


def time_k(code, step=8, fine=0):
    """Transform packed, normalized KGrid C++ to use the Y chord bounds."""
    assert 0 < step <= 4000 and 0 <= fine <= 1000
    start=code.index(' void row(int j){')
    end=code.index('\n};\nstruct Charge',start)
    direct=code[start:end].replace('void row(', 'void fine(')
    block=ROW.replace('BLOCK_LEN',str(step)).replace('FINE_COUNT',str(fine))
    return code[:start]+direct+block+code[end:]
