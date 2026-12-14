// Conditional clock with a winning share cap. C++17, integer outward enclosures.
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <vector>
using namespace std;
using Z=long long;
#ifdef BASELINE
constexpr bool baseline=true;
#else
constexpr bool baseline=false;
#endif
constexpr Z S=100000000,g=baseline?72000000:72263539,cap=240000000;
constexpr int D=32768,N=1024;
Z fl(Z x,Z b){assert(b>0);return x/b-(x%b<0);}
Z ce(Z x,Z b){return -fl(-x,b);}
Z dn(Z x,Z y){return fl(x*y,S);}
Z up(Z x,Z y){return ce(x*y,S);}
Z lo(Z x,Z y){return fl(x*S,y);}
Z hi(Z x,Z y){return ce(x*S,y);}
Z exphi(Z x){
 assert(-S<=x&&x<=0);
 Z l=S,h=S;
 for(int j=15;j>=1;--j){
  Z k=fl(dn(h,x),j);h=S+ce(up(l,x),j);l=S+k;
 }
 return h+1;
}
Z expo[2*D+1];
Z positive(Z x){return max(0LL,x);}
struct Linear{
 int m;
 Z dx;
 vector<Z> U,sum;
 Linear(const vector<Z> &V,Z M=4*S):m(int(V.size())-1),dx(S/m),U(V.size()),sum(V.size(),0){
  assert(S%m==0);
  for(int i=0;i<=m;i++){
   U[i]=min(M,V[i]);
   if(i>0){assert(U[i]<=U[i-1]);sum[i]=sum[i-1]+U[i]+U[i-1];}
  }
 }
 Z total()const{return ce(sum[m],2*m);}
 Z at(Z t,bool upper)const{
  assert(t>=0&&t<=S);
  if(t==S)return upper?total():fl(sum[m],2*m);
  int j=t/dx;
  Z h=t-j*dx;
  if(upper)return ce(sum[j],2*m)+ce(up(h,2*U[j]-fl((U[j]-U[j+1])*h,dx)),2);
  return fl(sum[j],2*m)+fl(dn(h,2*U[j]-ce((U[j]-U[j+1])*h,dx)),2);
 }
};
struct Edge{
 Z y,gap,ell0;
 int n,nb;
 vector<Z> L,J,Beta;
 const Linear &F;
 Edge(int n,int m,int index,int nb,const Linear &F,const Linear &Lcap):
        y((S/m)*index),gap(positive(F.total()-S)),n(n),nb(nb),L(nb),J(N),Beta(n+1),F(F){
   assert(y>0&&y<S&&S%(2*m*nb)==0&&S%n==0);
   Z cy=Lcap.at(y,false);
   ell0=max(dn(g,y),cy-gap);
   assert(ell0>0&&ell0<=S);
   for(int j=0;j<nb;j++){
     Z t=y*(2*j+1)/(2*nb);
     L[j]=min(ell0,max(dn(g,y-t),cy-Lcap.at(t,true)-gap));
   }
   vector<Z> ln(nb);
   for(int j=0;j<nb;j++)ln[j]=lo(L[j],ell0);
   for(int i=0;i<N;i++){
     Z sm=0;
     for(int j=0;j<nb;j++)sm+=lo(S,S-fl(i*ln[j],N));
     J[i]=fl(dn(sm,y),nb);
   }
   Z b=max(g,lo(S-F.at(y,true),S-y));
   assert(g<=b&&b<=S);
   for(int i=1;i<=n;i++){
    Z z=i*(S/n);
    Beta[i]=dn(b,z);
    assert(Beta[i]>0&&Beta[i]<=z);
   }
 }
 // upper bound ratio at lower z=(k-1)/n and upper remaining rank r=i/n.
 int ordinary(int i,int k)const{
  assert(k>=1&&k<=i&&i<=n);
  if(i*S<=y*n)return 0;
  const Z top=(k-1)*ell0*N;
  Z B=Beta[k-1];
  int l=0,h=D;
  while(h-l>1){
    int v=(l+h)/2;
    Z den=i*expo[2*B*v/S];
    assert(den>0);
    int j=top/den;
    bool ok=j<N&&(D-v)*den>=n*D*J[j];
    if(ok)l=v;else h=v;
  }
  return h;
 }
 Z bound(int capnum)const{
  vector<Z> dp(n+1);
  for(int j=0;j<n;j++){
   int r=min(n,n-j+1);
   for(int i=j+1;i<=min(n,j+capnum);i++){
    int k=i-j;
    dp[i]=max(dp[i],dp[j]+Z(k)*ordinary(r,k));
   }
  }
  return ce(dp[n]*S,n*D);
 }
};
void run(int capnum,int n,int m,int nb,int limit,bool details){
 assert(0<capnum&&capnum<=n&&n<=2000&&m<=2000&&nb<=100);
 vector<Z> upF(m+1);
 for(int j=0;j<=m;j++)upF[j]=hi(g,S-up(g,S-j*(S/m)));
 for(int j=1;j<=limit;j++){
  Linear F(upF), Lcap(upF,cap);
  for(int i=1;i<m;i++){
   Edge a(n,m,i,nb,F,Lcap);
   Z V=a.bound(capnum);
   if(V<S)upF[i]=min(upF[i],hi(g,S-up(g,V)));
   upF[i]=min(upF[i-1],upF[i]);
  }
  Linear New(upF);
  if(details)cerr<<j<<" bound "<<New.total()<<"\n";
  if(New.total()<=S||j==limit){
    for(Z v:upF)cout<<v<<" "; cout<<"\n";
    return;
  }
 }
}
int main(){
 for(int j=0;j<=2*D;j++)expo[j]=min(S,exphi(-fl(S*j,2*D)));
 run(800,800,100,25,6,false);
}
