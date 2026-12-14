// Exclusion of a second distinguished amount. C++17, all accepted boxes checked by integer bounds.
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <algorithm>
#include <array>
using namespace std;
using Z=long long;
constexpr Z S=100000000, c=72263539, c0=72000000;
Z fl(Z x,Z y){assert(y>0);return x/y-(x%y<0);}
Z ce(Z x,Z y){return -fl(-x,y);}
Z lo(Z x,Z y){return fl(x*S,y);}
Z hi(Z x,Z y){return ce(x*S,y);}
Z dn(Z x,Z y){return fl(x*y,S);}
Z up(Z x,Z y){return ce(x*y,S);}
Z pos(Z x){return max(0LL,x);}
Z p2(Z x){assert(x>=0); return dn(x,x);}
Z m2(Z x){assert(x>=0); return up(x,x);}
Z p3(Z x){return dn(p2(x),x);}
Z m3(Z x){return up(m2(x),x);}
struct I{Z l,h;};
using Box=array<I,5>;
Z nodes=0,leaves=0,depth=0;
constexpr Z ratecut=65000000,Wcut=47796000,Wbase=0;
constexpr Z Vmax=193000000;
constexpr Z Vmin=136060000;
Z root(Z a){assert(a>=0);Z l=0,h=4*S;assert(dn(h,h)>a);while(l<h-1){Z m=(l+h)/2;if(up(m,m)<=a)l=m;else h=m;}return l;}
Z negexp(Z z){ // lower Taylor polynomial for exp(-z)
 assert(0<=z&&z<=3*S);
 Z l=S,h=S;
 #pragma GCC unroll 15
 for(int i=15;i>=1;i--){Z L=S-ce(up(z,h),i);h=S-fl(dn(z,l),i);l=L;}
 return l;
}
I tauFun(Z z){ // includes Taylor remainder
 assert(0<=z&&z<=3*S);
 Z l=S,h=S;
 for(int i=21;i>=2;i--){Z L=S-ce(up(z,h),i);h=S-fl(dn(z,l),i);l=L;}
 return {l-1,h+1};
}
Z logUpper(Z W){
 Z p=W,z=0;
 for(int i=1;i<=18;i++){z+=ce(p,i);p=up(p,W);}
 return z+hi(p,19*(S-W));
}
Z logLower(Z w){
 Z p=w,z=0;
 for(int i=1;i<=12;i++){z+=p/i;p=dn(p,w);}
 return z;
}
struct Param{
 Z w,W,q,Q,d,D,g,G,h,H,a,A,b,B,ell,L,tau;
 Z t,F,mu,Mu,smax,Vcap,Kcap,Mcap,den;
 Param(Box r){
   w=r[0].l;W=r[0].h;q=S-W;Q=S-w;
   d=r[1].l;D=r[1].h;g=r[2].l;G=r[2].h;
   h=r[3].l;H=r[3].h;a=d+g;A=D+G;b=a+h;B=min(Vmax,A+H);
   t=r[4].l;F=r[4].h;
   mu=d+dn(t,g+h);Mu=min(Vmax,D+up(F,G+H));
   smax=min(Vmax,up(S-t,G+H));
   ell=logLower(w);L=min(ratecut,logUpper(W));
   tau=tauFun(L).l;
   den=dn(negexp(ce(L,2)),S+p2(ell)/32);
   Vcap=min(Vmax,hi(up(c,S+W),2*(S-c)));
   Kcap=up(Vcap,L);Mcap=up(W,Vcap);
   if(D<=S){
     // d-cq>=d*v-max(d,1/2)*v^2 if v<=min(d,1/2,(K-lambda*d/2)/(1+lambda/2)).
     Z dl=dn(c0,q);
     auto forbidden=[&](Z v){return up(D,S-v)+up(max(D,S/2),m2(v))<dl;};
     Z y=min(d,S/2),x=0;
     if(forbidden(y)){
       for(int i=0;i<16;i++){
         Z m=(x+y)/2;
         if(forbidden(m))y=m;else x=m;
       }
       Kcap=min(Kcap,y+ce(up(L,D+y),2));
       Mcap=min(Mcap,Kcap-dn(pos(ell-w),a));
     }
   }
 }
 Z sig(Z x,Z M)const{return lo(2*pos(x-M),S+Q);}
 Z density(Z K,Z s,Z r,Z x,Z V)const{
   Z y=dn(s,ell),z=y+p2(y)/2+p3(y)/6;
   Z e=dn(tau,s);
   Z mult=(r==0? S : (e>r?p2(S-hi(r,e)):0));
   // Lost probability from jumps across the current level.
   Z jump, rem=pos(K-dn(ell,a));
   if(r==0){
     Z err=ce(up(m2(L),pos(ce(V-a,4)-s)),2);
     jump=rem+min(err,ce(up(L,rem),2))+up(L,pos(A-x/2-s));
   }else jump=hi(rem+up(L,pos(ce(A,2)-dn(s,den))),den);
   Z root=pos(S-jump);
   Z wgain=lo(z,S+z);
   return dn(dn(q,root),S+dn(mult,wgain)/2);
 }
 bool contact(Z sa,Z k0,Z V)const{
   // Mass forced by the surplus of a trial at the least ordinary mark.
   if(G==0) return true;
   Z p0=dn(dn(S-c,p2(a)),S-ce(a,3));
   // Convex chord bound on max_Q Q(1+V log(1/Q)).
   assert(V>=S);
   Z twiceChord=2*S+up(44000000,V-S);
   p0=lo(p0,up(up(twiceChord,c),G));
   if(p0>S-t)return true;
   Z zz=dn(g,root(dn(tau,k0)));
   Z pmin=g+zz?pos(S-hi(up(F,G+H),g+zz)):0;
   pmin=max(pmin,p0);

   // Minimum conditional surplus after the distinguished arrival.
   Z x=pos(up(S-t,G)-dn(t,h));
   Z ratio=lo(dn(q,a)+dn(S-q,sa)/6,S+q);
   if(ratio<=G)return false;
   Z y=dn(dn(c0,pmin),ratio-G);
   return dn(q,y)>2*up(ratio,m2(x));
 }
 bool alower(Z r,Z area)const{
   // (q+r)E[max|O<=b] bound
   Z A0=q+r;
   Z e=lo(dn(c0,p2(A0)),S-c0);
   Z y=root(S+e);
   Z yh=root(S+hi(up(c0,m2(A0)),S-c0))+1;
   Z l=lo(dn(c0,A0),up(S-c0,yh));
   Z u=up(q,Mu)+up(r,B)-lo(dn(S-F,area),c);
   return u+up(pos(B-l),S-A0)<y-S;
 }
 bool bbound(Z V,Z z,Z hlog,Z area) const{
   // Conditional b. Lower rejection volume at D is at least r0+c*z.
   Z weight=min(S/2,2*m2(smax));
   Z pre=min(S-tau,up(weight,L)+up(S/2-weight,hlog));
   Z r0=S-pre-c;assert(r0>=0);
   Z e=V-b;
   assert(e>=0);
   Z u=pos(S/2-e);
   Z full=hi(S,6*(S-z));
   Z hiLoss=m2(u)-fl(2*p3(u),3);
   Z high=max(full,up(c,e)+hi(hiLoss,S-z));
   Z low=ce(4*m3(smax),3);
   Z beta=G+H?lo(lo(area,c),G+H):0;
   Z value=up(low,pos(L-beta))-dn(tau,p2(r0))/2;
   Z linear=pos(high-low-dn(tau,dn(r0,c)));
   Z quad=low+dn(tau,p2(c));
   Z zs=min(z,hi(linear,quad));
   Z zs0=min(z,lo(linear,quad));
   value+=up(linear,zs)-dn(quad,p2(zs0))/2;
   return S/2-c+dn(S-c,b)>value;
 }
 bool closes(int dep)const{
   if(dn(c0,q)>D||b>Vcap||mu+S/2>Vcap||Kcap<dn(ell,a))return true;
   int n=8<<min(4,dep/12);
   Z r=0,area=0,M=Mcap,V=Vcap,K=Kcap;
   for(int it=0;it<12;it++){
     Z z=W-r;
     Z V0=hi(up(c,S+up(q,Mu)+up(r,B))-dn(S-F,area),S-up(c,z));
     V=min(V,V0);
     if(b>V||mu+S/2>V||V<Vmin)return true;
     M=min(M,up(z,V)+up(r,B)-lo(area,c));
     if(M<dn(w,a))return true;
     Z sd=sig(d,M),sa=sig(a,M);
     if(sa+pos(b-max(a,M))>S||sd>c)return true;
     Z hl=min(L,logUpper(z));
     if(bbound(V,z,hl,area))return true;
     if(alower(r,area))return true;
     if(contact(sa,density(K,sd,0,d,V),V))return true;
     K=min({K,hi(M,tau),up(hl,V)+up(L-hl,min(B,V))-lo(area,c)});
     if(K<dn(ell,a))return true;
     Z ml=0,il=0;
     for(int j=0;j<n;j++){
       Z x=d+g*j/n;
       Z y=a+h*j/n;
       Z u=density(K,sig(x,M),0,x,V);
       Z v=density(K,sa+pos(y-max(M,a)),ce((j+1)*H,n),0,V);
       Z p=dn(g,u),b2=dn(h,v);
       Z i=2*n-2*j-1;
       ml+=p+b2;
       il+=dn(p,h+g*i/(2*n))+dn(b2,h*i/(2*n));
     }
     Z m=ml/n;
     area=max({area,il/n,dn(tau,p2(m))/2});
     if(m>up(c,W)||area>up(up(c,W),H))return true;
     Z nr=lo(max(m,H?lo(area,H):0),c);
     if(nr>W)return true;
     if(nr<=r&&it>0)break;
     r=max(r,nr);
   }
   return false;
 }
};
bool visit(Box r,int dep=0){
 nodes++;
 depth=max(depth,(Z)dep);
 Param p(r);
 if(p.closes(dep)){leaves++;return true;}
 if(dep>=76){
  for(auto a:r)cerr<<a.l<<" "<<a.h<<" ";
  cerr<<"\n";
  return false;
 }
 Z wt[5]={3,2,2,2,1};
 Z best=0;int j=-1;
 for(int i=0;i<5;i++){
   Z k=(r[i].h-r[i].l)*wt[i];if(k>best)best=k,j=i;
 }
 assert(j!=-1);
 Box b=r;
 Z m=(r[j].l+r[j].h)/2;
 r[j].l=b[j].h=m;
 return visit(r,dep+1)&&visit(b,dep+1);
}
int main(){
 assert(negexp(ratecut)>S-Wcut);
 
 assert(up(c,S+Wcut)<dn(Vmax,2*(S-c)));
 Box r={I{Wbase,Wcut},I{dn(S-Wcut,c0),Vmax},I{0,Vmax},I{0,Vmax},I{0,S}};
 bool pass=visit(r);
 cout<<(pass?"pass ":"inconclusive ")<<Wcut<<" "<<ratecut<<" nodes "<<nodes<<" leaves "<<leaves<<" depth "<<depth<<"\n";
 return pass?0:1;
}
