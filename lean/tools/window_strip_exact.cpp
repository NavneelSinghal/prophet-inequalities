// Fixed-point enclosures for the strip inequalities. Q=2^50. Integer
// products are checked before rounding, dyadic scales make the proposed
// controls exactly representable even when passed back to the search.
namespace Proof {
constexpr Z Q=Z(1)<<50;
struct I {
 X lo,hi;
 I(Z n=0):lo(X(n)*Q),hi(lo){}
 I(X x,X y):lo(x),hi(y){assert(x<=y && x>-(X(1)<<85) && y<(X(1)<<85));}
 static I raw(X a){return {a,a};}
 static X fl(X a,X b){assert(b>0);return a/b-(a%b<0);}
 static I frac(X n,X d){assert(d>0);return {fl(n*Q,d),-fl(-n*Q,d)};}
 friend I operator+(I a,I b){return {a.lo+b.lo,a.hi+b.hi};}
 friend I operator-(I a,I b){return {a.lo-b.hi,a.hi-b.lo};}
 I& operator+=(I b){return *this=*this+b;}
 I& operator-=(I b){return *this=*this-b;}
 static X mul(X a,X b){X v;assert(!__builtin_mul_overflow(a,b,&v));return v;}
 friend I operator*(I a,I b){
   X l=mul(a.lo,b.lo),u=mul(a.hi,b.hi);
   if(a.lo<0 || b.lo<0){
     X c=mul(a.lo,b.hi),d=mul(a.hi,b.lo),z=l;
     l=min({l,u,c,d});u=max({z,u,c,d});
   }
   // The compiler performs arithmetic right shifts on signed 128-bit values.
   return {l>>50,(u>>50)+((u&(Q-1))!=0)};
 }
 friend I operator/(I a,I b){
   assert(b.lo>0);
   return {fl(mul(a.lo,Q),a.lo<0?b.lo:b.hi),-fl(mul(-a.hi,Q),a.hi<0?b.hi:b.lo)};
 }
 I upper()const{return raw(hi);}
};
using P=IntervalPoly;
struct Values {P t,a,c;};
Values eval(const KGrid &grid,int i,I p0,I dp,I p1){
  const auto &m=grid.mom[i];
  constexpr int d=6;
  I t[7],a[7],c[7],end;
  for(int h=Aord;h>=0;--h){
    for(int k=d;k>=1;k--){
      t[k]=p0*t[k]+dp*t[k-1];
      a[k]=p0*a[k]+dp*a[k-1];
      c[k]=p0*c[k]+dp*c[k-1];
    }
    I T=I::frac(m.T[h],S),C=I::frac(X(m.Q[h])*(h+1)*(h==Aord?6:1),S);
    t[0]=p0*t[0]+T;a[0]=p0*a[0]+T*I(h+1);
    c[0]=p0*c[0]+C;end=p1*end+C;
  }
  for(I z:c)end=end-z;
  c[d]=c[d]+I(max(X(0),end.lo),max(X(0),end.hi));
  auto poly=[&](I v[]){
    P w;w.d=d;
    for(int i=0;i<=d;i++){
      int choose=1;
      for(int j=i;j<=d;j++){
        w.v[j]=w.v[j]+v[i]*I(choose);
        choose=choose*(d-j)/(j-i+1);
      }
    }
    return w;
  };
  return {poly(t),poly(a),poly(c)};
}
static Z passed=0,kfix=0,dfix=0,failed=0,maxk=0,maxd=0;
bool positive(const P &p,bool strict=false){
  for(int i=0;i<=p.d;i++)if(p.v[i].lo<(strict?1:0))return false;
  return true;
}
bool verify(const KGrid &grid,int a,int e,int l,int r,int left,int right,int next,
            double kk[],double sl[],double debit[],double past[]){
  auto &b=grid.b;
  assert(0<=left && left<=next && next<=right && left<right && right<=M);
  int n=right-left;
  auto frac=I::frac;
  I tb=frac(a+1,M),te=frac(e,M),p0=frac(l-1,N),p1=frac(r-1,N),dp=frac(r-l,N);
  assert(X(r-1)*b.PR[right]*5<=X(4)*N*2*M*S);
  auto f=eval(grid,left,p0,dp,p1),g=eval(grid,right,p0,dp,p1);
  // p0 is u=0, where truncation did not discard any terms.
  if(right<M && g.t.v[0].lo<=te.hi)return false;
  auto H=[&](int i){return frac(b.J[i],S);};
  auto L=[&](int i){return frac(b.L[i],S);};
  auto R=[&](int i){return frac(S,b.L[i]);};
  X er=0,eh=0,el=0;
  I rl=R(left),rr=R(right),hl=H(left),hr=H(right),ll=L(left),lr=L(right);
  for(int k=left+1;k<right;k++){
    I z=frac(k-left,n);
    er=max(er,(R(k)-rl-z*(rr-rl)).hi);
    eh=max(eh,(H(k)-hl-z*(hr-hl)).hi);
    el=max(el,(ll+z*(lr-ll)-L(k)).hi);
  }
  I r0=rl+I::raw(er),r1=rr+I::raw(er),h0=hl+I::raw(eh),h1=hr+I::raw(eh);
  I v=I(1)/(I(1)-p1*frac(b.PR[right],2*M*S)),v2=v*v,v3=v*v2,W=frac(n,M),lambda=p1*ll;
  I B=frac(right,2*M)*(v+v2),E=frac(right,3*M)*(v+v2+v3);
  I et=lambda*(I(1)+I(2)*lambda*B)*W*W*frac(1,8);
  I ea=I(2)*lambda*(I(1)+I(3)*lambda*E)*W*W*frac(1,8);
  I ec=frac(X(n)*(b.L[left]-b.L[right]),2*(b.PR[right]-b.PR[left]));
  P p(p0,p1),x(frac(l,N),frac(r,N));
  P D[2]={r0+p*(f.a-ea),r1+p*(g.a-ea)};
  P T[2]={f.t-et,g.t-et};
  if(!positive(D[0],true)||!positive(D[1],true))return false;
  if(!positive(g.c-f.c)||!positive(P(te)-T[0]))return false;
  P cextra=(g.c-f.c)*ec;
  P V[2]={x*(r0*h0+p*(f.c+cextra)),x*(r1*h1+p*(g.c+cextra))};
  P dt=g.t-f.t;
  if(!positive(dt,true))return false;
  if(r==1){
    // When p=0 the chord is the identity, and next can be exactly e.
    if(X(right-next)*grid.mom[left].T[0]+X(next-left)*grid.mom[right].T[0]>X(n)*e*(S/M))return false;
  }else if(!positive(P(te)-T[0]-dt*frac(next-left,n)))return false;
  auto up=[](double z){assert(abs(z)<1024);return Z(ceil(z*Q));};
  Z offset[3],speed[3],lower[3];
  for(int j=0;j<3;j++){
    speed[j]=up(sl[j]);assert(speed[j]>=0);
    offset[j]=max(up(kk[j]),up(past[j]));
    lower[j]=-up(-debit[j]);
  }
  auto coeff=[](Z z[3],Z pad){return P(I::raw(z[0]+pad),I::raw(z[1]+pad),I::raw(z[2]+pad));};
  P speedP=coeff(speed,0);
  P delta0=speedP*(T[0]-tb),delta1=speedP*(T[1]-tb);
  Z bump=0;
  for(;;){
    P off=coeff(offset,bump);
    P E0=off+delta0,E1=off+delta1;
    if(positive(D[0]*E0-V[0])&&positive(D[1]*E1-V[1])&&
       positive(D[0]*E1+D[1]*E0-V[0]-V[1]))break;
    bump=bump?bump*4:8;
    if(bump>(Z(1)<<26))return false;
  }
  P num=x*(P(I(1))-x)*((ll-I::raw(el))*dt-(ll-lr)*(te-T[0]));
  Z down=0;
  while(!positive(num-coeff(lower,-down)*dt)){
    down=down?down*4:64;
    if(down>(Z(1)<<30))return false;
  }
  for(int j=0;j<3;j++){
    Z q=offset[j]+bump;
    Z carry=q+ce(X(speed[j])*(e-a-1),M);
    assert(abs(carry)<4*Q && abs(q)<4*Q && abs(lower[j]-down)<4*Q);
    kk[j]=q/double(Q);past[j]=carry/double(Q);debit[j]=(lower[j]-down)/double(Q);
  }
  kfix+=bump>0;dfix+=down>0;passed++;
  maxk=max(bump,maxk);maxd=max(down,maxd);
  return true;
}
}
