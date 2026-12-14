// Integer bounds for a covered family of clock profiles.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <array>
#include <vector>
#include <fstream>
#include <string>
#include <cstdlib>
using namespace std;
using Z=long long;using X=__int128;
#ifdef BASELINE
constexpr bool baseline=true;
#else
constexpr bool baseline=false;
#endif
constexpr Z S=1000000000, g=baseline?720000000:722635390;
constexpr int H=100,K=22,M=4000,N=1000,block=8,Aord=54;
static_assert(M%H==0&&S%M==0&&S%N==0);
Z fl(X a,Z b){assert(b>0);return Z(a/b)-(a%b<0);}
Z ce(X a,Z b){return -fl(-a,b);}
Z dn(Z a,Z b){return fl(X(a)*b,S);}
Z up(Z a,Z b){return ce(X(a)*b,S);}
Z lo(Z a,Z b){return fl(X(a)*S,b);}
Z hi(Z a,Z b){return ce(X(a)*S,b);}
Z ln2lo=693147180;
Z loglo(int i,int n){
 assert(i>0&&i<=n&&n<=M);
 Z a=0;
 while(2*i<=n)i*=2,a+=ln2lo;
 Z t=Z(n-i)*S/(n+i),u=t*t/S;
 Z r=0;
 for(int k=31;k>=1;k-=2)r=S/k+r*u/S;
 return a+2*(t*r/S);
}
struct Profile{
 array<Z,H+1> U{},L{};
 // F^-1 is concave. Add one possible upper bound at i/M.
 bool envelope(int i,Z val,bool impose=false){
  int pts=0;
  int a[H+2];Z r[H+2];
  auto add=[&](int t,Z f){
    Z v=lo(S,f);
    while(pts>=2&&
     (r[pts-1]-r[pts-2])*(t-a[pts-1])<=(v-r[pts-1])*(a[pts-1]-a[pts-2]))pts--;
    a[pts]=t;r[pts]=v;pts++;
  };
  constexpr int h=M/H;
  for(int j=0;j<=H;j++){
   if(i>0&&i%h&&i<(j*h)&&i>(j-1)*h)add(i,val);
   add(j*h,j*h==i?min(val,U[j]):U[j]);
  }
  int q=1;Z last=0;int t0=0;Z total=0;
  for(int j=0;j<=H;j++){
   if(i>0&&i%h&&i<j*h&&i>(j-1)*h){
    total+=(last+val)*(i-t0);t0=i;last=val;
   }
   int t=j*h;
   while(t>a[q])q++;
   Z d=fl((t-a[q-1])*r[q]+(a[q]-t)*r[q-1],a[q]-a[q-1]);
   Z z=min(U[j],hi(S,d));
   if(t==i)z=min(z,val);
   if(z<L[j])return false;
   if(impose)U[j]=z;
   total+=(last+z)*(t-t0);t0=t;last=z;
  }
  if(impose)for(int i=1;i<=H;i++)assert(U[i]<=U[i-1]);
  return total>2*M*S;
 }
 bool split(int j,Z val){
  if(j>0)L[j]=max(L[j],val);
  else U[-j]=min(U[-j],val);
  return envelope(-1,S,true);
 }
};
struct Bounds{
 array<Z,M+1> U{},L{},W{},J{},D{},sig{},PR{},B{};
 Z base=0, prefix=0, qs=0;
 void build(Profile &P,Z qstar,Z lambda){
  constexpr int h=M/H;
  for(int j=0;j<M;j++){
   int k=j/h;
   U[j]=ce(P.U[k]*(h-j%h)+P.U[k+1]*(j%h),h);
  }
  U[M]=P.U[H];L[M]=g;
  // Early lower profile from finite activity
  array<Z,M+1> early{};
  Z surv=S-g;
  assert(!qstar || (0<lambda && lambda<=S));
  if(qstar)for(int j=1;j<=M;j++){
   surv=min(S,surv+ce(up(g,hi(S,surv)+lambda),M));
   early[j]=lo(g,surv);
  }
  for(int j=M;j>=1;j--){
   Z l=max(L[j],early[j]),u=U[j];
   if(j%h==0)l=max(l,P.L[j/h]);
   for(int k=0;k<16;k++){
    Z m=(l+u)/2;
    if(P.envelope(j,m))u=m;else l=m;
   }
   L[j-1]=l;assert(l<=U[j-1]);
  }
  array<Z,M+1> cost{};
  for(int j=0;j<=M;j++){
   Z x=j*(S/M);
   Z d0=S-x-(j?dn(x,loglo(j,M)):0);
   cost[j]=d0+hi(S,U[j])-lo(S,g);
   if(j<M)W[j]=dn(L[j+1],U[j+1]);
  }
  W[M]=W[M-1];
  for(int i=1;i<=M;i++){assert(U[i]<=U[i-1]);assert(L[i]<=L[i-1]);assert(W[i]<=W[i-1]);}
  array<Z,M> kernel{};
  if(qstar){
   array<Z,M+1> su{},sl{},jj{};
   for(int i=0;i<M;i++){
    su[i+1]=su[i]+U[i]+U[i+1];
    sl[i+1]=sl[i]+L[i]+L[i+1];
    jj[i+1]=jj[i]+W[i];
   }
   auto tmax=[&](int h){
    Z z=0;
    for(int i=0;i<h;i++){
     Z a=S-ce(su[h]-su[i],2*M);
     if(a<=0)return 2*S;
     z+=hi(S,a);
    }
    return ce(z,M);
   };
   auto tmin=[&](int h){
    Z z=0;for(int i=1;i<=h;i++){
      Z a=S-fl(sl[h]-sl[i],2*M);
      if(a<=0)return 2*S;
      z+=lo(S,a);
    }
    return fl(z,M);
   };
   int y0=0,y1=0;
   while(y0<M&&tmax(y0+1)<=qstar)y0++;
   while(y1<M&&tmin(y1)<qstar)y1++;
   assert(0<y0&&y0<=y1&&y1<M);
   Z A=0;
   for(int i=0;i<y1;i++){
    Z a=S-ce(su[y1]-su[i],2*M);
    assert(a>0);
    A+=hi(S,dn(a,a));
   }
   Z denom=S+up(U[y0],ce(A,M));
   vector<Z> weight(y0);
   Z ar=0,br=0,al=0,bl=0;
   for(int i=0;i<y0;i++){
    Z a=S-fl(sl[y0]-sl[i+1],2*M);
    weight[i]=lo(S,up(a,a));ar+=weight[i];br+=dn(weight[i],jj[i]/M);
   }
   Z km=0;
   for(int i=0;i<y0;i++){
    ar-=weight[i];br-=dn(weight[i],jj[i]/M);
    Z j1=dn(al/M,jj[y0]/M)-ce(bl,M);
    Z j2=dn(al/M,br/M)-up(ce(bl,M),ce(ar,M));
    kernel[i]=max(0LL,lo(j1+dn(L[y1],j2),denom));
    km=max(km,kernel[i]);
    al+=weight[i];bl+=up(weight[i],ce(jj[i+1],M));
   }
   Z c=lo(S-10000,S+km);
   for(int i=0;i<y0;i++){
    kernel[i]=dn(kernel[i],c);
    Z w=dn(S-kernel[i],W[i]);
    assert(w>=up(c,W[i]));
    W[i]=w;
   }
  }
  Z value=0;
  for(int j=0;j<M;j++){
   value+=U[j]+U[j+1]+up(W[j],cost[j]+cost[j+1])-dn(kernel[j],U[j]+U[j+1]-L[j]-L[j+1]);
   PR[j+1]=PR[j]+L[j]+L[j+1];
   D[j+1]=D[j]+W[j];
   J[j+1]=ce(D[j+1],M);
   sig[j+1]=sig[j]+D[j]+D[j+1];
   Z m=S*10;
   for(int k=int(j*(S-g)/S);k<=j;k++)m=min(m,Z(k)*W[k]/M);
   B[j+1]=B[j]+m;
  }
  base=ce(value,2*M);
  // Bound the entire constant part of the distinguished tail at once.
  qs=qstar;
  if(qstar){
    auto tmin=[&](int h){
     Z z=0;for(int j=0;j<h;j++){
      Z a=S-fl(2*PR[h]-PR[j]-PR[j+1]-ce(L[j]-L[j+1],2),4*M);
      if(a<=0)return 2*S;
      z+=lo(S,a);
     }
     return fl(z,M);
    };
    auto tmax=[&](int h){
     Z z=0;for(int i=0;i<=h;i++){
      Z a=S-ce(PR[h]-PR[i],2*M);
      if(a<=0)return 2*S;
      z+=((i&&i<h)?2:1)*hi(S,a);
     }
     return ce(z,2*M);
    };
    int y=0;while(y+1<M&&tmax(y+1)<=qstar)y++;
    int u=y+1;while(u<M&&tmin(u)<qstar)u++;
    assert(y&&u<M);
    Z val=0;
    for(int j=0;j<y;j++){
      Z a=S-fl(2*PR[y]-PR[j]-PR[j+1]-ce(L[j]-L[j+1],2),4*M);
      val+=lo((2*D[u]-D[j]-D[j+1])/(2*M),a);
    }
    prefix=up(qstar,J[u])-fl(val,M);
  }
 }
};
struct Mom{
 Z T[Aord+1]{},Q[Aord+1]{};
};
struct KGrid{
 const Bounds &b;
 vector<Mom> mom;
 // Upper K and lower L(Y), for positive grid probabilities.
 vector<Z> Ktop,fx;
 KGrid(const Bounds &b):b(b),mom(M+1),Ktop(M*N),fx(M*N){
  for(int i=1;i<=M;i++)moments(i);
  for(int j=1;j<=N;j++)row(j);
 }
 void moments(int i){
  Mom &q=mom[i];
  auto &P=b.PR;
  for(int l=0;l<i;l+=block){
   int r=min(i,l+block);
   int k=(l+r)/2;
   Z midP2= P[k]+P[k];
   if((l+r)%2)midP2=P[k]+P[k+1]+ce(b.L[k]-b.L[k+1],2);
   // midpoint s is on scale 4*M*S
   Z avgJ=ce(b.sig[r]-b.sig[l],2*M*(r-l));
   Z sm=(2*P[i]-midP2)/(4*M);
   Z sl=ce(P[i]-P[l],2*M),sr=ce(P[i]-P[r],2*M);
   Z pl=S,pr=S,pm=S;
   for(int h=0;h<=Aord;h++){
    q.T[h]+=(r-l)*pm;
    q.Q[h]+=(r-l)*up(avgJ,pl+pr);
    if(h<Aord){
     pm=dn(pm,sm);pl=up(pl,sl);pr=up(pr,sr);
    }
   }
  }
  for(int k=0;k<=Aord;k++){
   q.T[k]/=M;q.Q[k]=ce(q.Q[k],2*M);
  }
 }
 void row(int j){
  int p=j-1;
  int i=0;
  Z T=0,A=0,C=16000,past=0;
  auto get=[&](int v,Z &t,Z &a,Z &c){
   t=0;a=0;c=0;
   if(p*b.PR[v]>Z(2*M)*N*g){t=2*S;return;}
   auto &q=mom[v];
   for(int k=Aord;k>=0;k--){
    t=q.T[k]+(p*t/N);
    a=(k+1)*q.T[k]+(p*a/N);
    c=(k+1)*q.Q[k]+(p*c+N-1)/N;
   }
   c+=16000;
  };
  auto bound=[&](Z delta){
    Z hc=ce(delta*p,N);
    Z den=S-up(hc,b.L[i]);
    Z wt=hi(delta,dn(den,den));
    Z R=b.J[i]+up(delta,b.W[i]);
    Z f=p*b.L[i+1]/N;
    Z num=R+up(f,C+up(wt,R));
    Z d=S+dn(f,A+wt);
    return min(R,hi(num,d));
  };
  Z t=0,a=0,c=0;
  get(1,t,a,c);
  for(int m=0;m<M;m++){
   Z target=(m+1)*(S/M);
   while(i+1<M&&t<=target){
    past=max(past,bound(S/M));
    i++;T=t;A=a;C=c;get(i+1,t,a,c);
   }
   Z f=p*b.L[i+1]/N;
   Z d=min(S/M,hi(target-T,S+dn(f,A)));
   int id=m*N+j-1;
   Ktop[id]=max(past,bound(d));
   fx[id]=b.L[i+1];
  }
 }
};
struct Charge{
 const Bounds &b;
 array<Z,K+1> v{},partial{};
 Z cost=0;
 void finish(){
  Z x0=0,x1=0,y0=0,y1=0;
  for(int j=0;j<K;j++){
   Z slope=(v[j+1]-v[j])*K;
   for(int h=j*M/K;h<=(int)((j+1)*M-1)/K;h++)assert(slope+b.W[h]>=0);
   partial[j+1]=partial[j]+v[j]+v[j+1];
   Z l=loglo(j+1,K),u=l+120;
   Z a0=fl((S+l)*(j+1),K),a1=ce((S+u)*(j+1),K);
   Z b0=fl((S+2*l)*(j+1)*(j+1),4*K*K);
   Z b1=ce((S+2*u)*(j+1)*(j+1),4*K*K);
   Z k=v[j]-j*(v[j+1]-v[j]);
   cost+=up(k,k>=0?a1-x0:a0-x1)+up(slope,slope>=0?b1-y0:b0-y1);
   x0=a0;x1=a1;y0=b0;y1=b1;
  }
 }
 // charge at t=i/M, probability j/N.
 Z price(int i,int j)const{
  if(i==0)return fl(j*v[0],N);
  int z=i*(N-j),k=z/N,r=z%N;
  X q=X(N)*(b.sig[i]-b.sig[k])-X(r)*(2*b.D[k]+ce(Z(r)*b.W[k],N));
  Z J=fl(q,Z(2)*M*i*N);
  constexpr Z d=Z(M)*N;
  auto area=[&](int x){
   int h=x*K/d;Z r=Z(x)*K%d;
   return X(partial[h])*d*d+X(r)*(X(2)*d*v[h]+X(r)*(v[h+1]-v[h]));
  };
  return J+fl((area(i*N)-area(z))*M,Z(2)*K*d*d*i);
 }
};
Z mix(Z a,Z b,Z num,Z den){
 assert(0<=num&&num<=den);
 if(num==0)return a;
 if(num==den)return b;
 return a+ce(X(num)*(b-a),den);
}
struct Path{
 const Bounds &b;
 vector<Z> base,loss;
 array<Z,M> prefixCost{};
 Z q0,q1;
 Path(KGrid &k,Charge &c,Z loq,Z hiq):b(k.b),base(M*N),loss(M*N),q0(loq),q1(hiq){
  for(int i=0;i<M;i++)for(int j=1;j<=N;j++){
   int id=i*N+j-1;
   // Ordinary labels always pay the full kernel term, even at j == N.
   Z charge=c.price(i,j);
   base[id]=ce(j*k.Ktop[id],N)-charge;
   if(j==N)prefixCost[i]=-charge;
   Z factor=((j*k.fx[id])/N)*(N-j)/N;
   loss[id]=dn(factor,b.B[i]/M);
  }
 }
 Z solve(bool special)const{
  vector<Z> ft0(N+1),ft1(N+1),v0(N+1),v1(N+1);
  for(int i=M-1;i>=0;i--){
   Z t=i*(S/M);
   Z h=max(dn(150000000,t),lo(dn(277000000,t),S+up(1085000000,t)));
   int l=0,r=0;
   if(!special)r=N-int(max(h,q0)/(S/N));
   else if(t+S/M<=q0)l=r=N;
   else if(t<q1)r=N;
   else{
    Z coef=(!baseline && q0>=250000000)?450000000:0;
    r=N-int(max(h,dn(coef,q0))/(S/N));
   }
   assert(0<=l&&l<=r&&r<=N);
   // Only the distinguished prefix has its kernel accounted for in b.prefix.
   bool prefix=special && t+S/M<=b.qs;
   if(prefix)assert(l==N && r==N);
   for(int j=l;j<=r;j++){
    int id=i*N+j-1;
    Z v=prefix?prefixCost[i]:(j?base[id]:0);
    Z a=ft0[j],d=mix(a,ft1[j],b.B[i],b.B[i+1]);
    a+=v;
    d+=v-(j?loss[id]:0);
    if(j>l){
     a=max(a,mix(v0[j-1],v1[j-1],1,N-j+1));
     d=max(d,v1[j-1]);
    }
    v0[j]=a;v1[j]=d;
   }
   for(int j=r+1;j<=N;j++){
    v0[j]=mix(v0[r],v1[r],j-r,N-r);
    v1[j]=v1[r];
   }
   swap(v0,ft0);swap(v1,ft1);
  }
  return ft0[N];
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 Z qstar=atoll(argv[3]);
 Z lambda=atoll(argv[4]);
 assert(0<=qstar && qstar<S && qstar%(S/M)==0);
 Profile P;P.L.fill(g);
 ifstream u0(argv[1]);
 for(auto &v:P.U){assert(u0>>v);v*=10;}
 assert(P.envelope(-1,S,true));
 ifstream proof(argv[2]);
 bool ok=true;
 int count;assert(proof>>count && count>0);
 for(int n=0;n<count;n++){
  Profile p=P;int k;assert(proof>>k);
  bool active=true;
  for(int j=0;j<k;j++){int i;Z v;assert(proof>>i>>v);assert(0<abs(i)&&abs(i)<H&&g<=v&&v<=3*S);if(active)active=p.split(i,v);}
  assert(active);
  Bounds b;b.build(p,qstar,lambda);
  assert(b.J[M]<=3*S);
  KGrid e(b);
  int tests;assert(proof>>tests && tests>0);
  for(int t=0;t<tests;t++){
   Z q0,q1;assert(proof>>q0>>q1);
   assert(qstar<=q0&&q0<q1&&q1<=(baseline?S:522050000));
   Charge c{b};for(auto &v:c.v){assert(proof>>v);assert(-S<=v&&v<=S);}
   c.finish();
   Path path(e,c,q0,q1);
   assert(path.solve(false)<=0);
   Z dv=ce(path.solve(true),M);
   Z ub=b.base+b.prefix+c.cost+dv;
   cout<<n<<" "<<q0<<" "<<q1<<" "<<b.base<<" "<<b.prefix<<" "<<c.cost<<" "<<dv<<" "<<ub<<(ub<=S?" pass":" FAIL")<<'\n'<<flush;
   if(ub>S)ok=false;
  }
 }
 return ok?0:1;
}
