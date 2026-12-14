// Floating-point feasibility experiment. Polynomials over u in [0,1] are
// stored in the basis u^i (1-u)^(d-i), without the binomial normalization.
// The sign of every coefficient is sufficient for a sign on the interval.
struct Poly {
 int d=0;
 double v[23]{};
 Poly(double a=0){v[0]=a;}
 Poly(double a,double b):d(1){v[0]=a;v[1]=b;}
 Poly(double a,double b,double c):d(2){v[0]=a;v[1]=2*b;v[2]=c;}
 Poly elev(int k)const {
   Poly a=*this;
   while(a.d<k){
    a.d++;
    for(int i=a.d;i>=1;i--)a.v[i]+=a.v[i-1];
   }
   return a;
 }
 double at(int j)const{
   if(!j)return v[0];
   if(j==2)return v[d];
   double s=0;for(int i=0;i<=d;i++)s+=v[i];
   return s/(1<<d);
 }
 friend Poly operator+(Poly a,Poly b){
   a=a.elev(b.d);b=b.elev(a.d);
   for(int i=0;i<=a.d;i++)a.v[i]+=b.v[i];
   return a;
 }
 friend Poly operator-(Poly a,Poly b){
   a=a.elev(b.d);b=b.elev(a.d);
   for(int i=0;i<=a.d;i++)a.v[i]-=b.v[i];
   return a;
 }
 friend Poly operator*(Poly a,Poly b){
   Poly c;c.d=a.d+b.d;assert(c.d<23);
   for(int i=0;i<=a.d;i++)for(int j=0;j<=b.d;j++)c.v[i+j]+=a.v[i]*b.v[j];
   return c;
 }
};
struct Triple {Poly t,a,c;};
struct BW {
 const KGrid& grid;
 const Bounds& b;
 const Charge& price;
 const PriceBounds& rates;
 int l,r,left=0;
 double p0,p1,x0,x1;
 double past[3]{};
 BW(const KGrid& grid,const Charge& pr,const PriceBounds& rates,int l,int r):
 grid(grid), b(grid.b),price(pr),rates(rates),l(l),r(r),
 p0((l-1.)/N),p1((r-1.)/N),x0(l/double(N)),x1(r/double(N)) { assert(l>0); }
 // Expand a positive moment polynomial in u around p0. Retain the first
 // seven coefficients; charge all higher powers to u^6 for C.
 Triple eval(int i){
   auto &m=grid.mom[i];
   constexpr int d=6;
   double t[d+1]{},a[d+1]{},c[d+1]{},endc=0;
   for(int h=Aord;h>=0;--h){
     for(int k=d;k>=1;k--){
       t[k]=p0*t[k]+(p1-p0)*t[k-1];
       a[k]=p0*a[k]+(p1-p0)*a[k-1];
       c[k]=p0*c[k]+(p1-p0)*c[k-1];
     }
     double T=m.T[h]/double(S),C=m.Q[h]/double(S)*(h+1)*(h==Aord?6:1);
     t[0]=p0*t[0]+T;a[0]=p0*a[0]+T*(h+1);
     c[0]=p0*c[0]+C;endc=p1*endc+C;
   }
   for(double z:c)endc-=z;
   c[d]+=max(endc,0.);
   auto poly=[&](double v[]){
    Poly w;w.d=d;
    for(int i=0;i<=d;i++){
      double choose=1;
      for(int j=i;j<=d;j++){
        w.v[j]+=v[i]*choose;
        choose=choose*(d-j)/(j-i+1);
      }
    }
    return w;
   };
   return {poly(t),poly(a),poly(c)};
 }
 int fit(double p,double t,int lo){
   int hi=M;
   while(lo+1<hi){
     int k=(lo+hi)/2;
     double z=0;
     for(int h=Aord;h>=0;--h)z=p*z+grid.mom[k].T[h]/double(S);
     if(z<=t)lo=k;else hi=k;
   }
   return lo;
 }
 // Each returned entry bounds the charge at both time endpoints and
 // lower bounds the debit multiplied by (1-x).
 struct Entry{double c,d,l;};
 array<Entry,3> block(int a,int e){
   double tb=(a+1.)/M, te=e/double(M);
   int next=fit(p1,te,left),right=fit(p0,te,left)+1;
   auto f=eval(left),g=eval(right);
   int n=right-left;
   auto H=[&](int i){return b.J[i]/double(S);};
   auto L=[&](int i){return b.L[i]/double(S);};
   auto P=[&](int i){return b.PR[i]/(2.*M*S);};
   auto R=[&](int i){return 1/L(i);};
   double er=0,eh=0,el=0;
   for(int k=left+1;k<right;k++){
     double z=double(k-left)/n;
     er=max(er,R(k)-R(left)-z*(R(right)-R(left)));
     eh=max(eh,H(k)-H(left)-z*(H(right)-H(left)));
     el=max(el,L(left)+z*(L(right)-L(left))-L(k));
   }
   double r0=R(left)+er,r1=R(right)+er,h0=H(left)+eh,h1=H(right)+eh;
   double v=1/(1-p1*P(right));
   assert(v<=5.0);
   double v2=v*v,v3=v*v2,W=n/double(M),lambda=p1*L(left);
   double B=right*(v+v2)/(2*M),E=right*(v+v2+v3)/(3*M);
   double et=lambda*(1+2*lambda*B)*W*W/8;
   double ea=2*lambda*(1+3*lambda*E)*W*W/8;
   double ec=W*(L(left)-L(right))/(4*(P(right)-P(left)));
   Poly p(p0,p1),x(x0,x1);
   Poly D[2]={r0+p*(f.a-ea),r1+p*(g.a-ea)};
   Poly T[2]={f.t-et,g.t-et};
   Poly cextra=(g.c-f.c)*ec;
   Poly V[2]={x*(r0*h0+p*(f.c+cextra)),x*(r1*h1+p*(g.c+cextra))};
   Poly dt=g.t-f.t;
   for(int i=0;i<=dt.d;i++)assert(dt.v[i]>0);
   // For z between the common Y endpoints check
   //   D(z) [ k(u) + s(u) (T_lower(z)-tb) ] >= x N(z).
   // Check all three quadratic Bernstein controls in z. First solve for
   // the endpoint controls of k, then raise its middle control as needed.
   double sl[3]={},kk[3]={},debit[3]={};
   for(int i=0;i<3;i++){
     double d0=D[0].at(i),d1=D[1].at(i),m0=V[0].at(i),m1=V[1].at(i);
     double t0=T[0].at(i)-tb,t1=T[1].at(i)-tb;
     assert(min(d0,d1)>0 && t1>t0);
     sl[i]=max(0.,(m1/d1-m0/d0)/(t1-t0));
     kk[i]=max({m0/d0-sl[i]*t0,m1/d1-sl[i]*t1,
             (m0+m1-sl[i]*(d0*t1+d1*t0))/(d0+d1)});
   }
   sl[1]=max(0.,2*sl[1]-.5*(sl[0]+sl[2]));
   kk[1]=2*kk[1]-.5*(kk[0]+kk[2]);
   for(int j=0;j<3;j++)kk[j]=max(past[j],kk[j])+1e-12;
   Poly speed(sl[0],sl[1],sl[2]),offset(kk[0],kk[1],kk[2]);
   Poly E0=offset+speed*(T[0]-tb),E1=offset+speed*(T[1]-tb);
   auto raise=[&](Poly residual, Poly weight){
     Poly norm=(Poly(0,1,0)*weight).elev(residual.d);
     residual=residual.elev(norm.d);
     assert(residual.v[0]>=-1e-10 && residual.v[residual.d]>=-1e-10);
     for(int i=1;i<residual.d;i++){
       assert(norm.v[i]>0);
       kk[1]=max(kk[1],.5*offset.v[1]-residual.v[i]/norm.v[i]);
     }
   };
   raise(D[0]*E0-V[0],D[0]);
   raise(D[1]*E1-V[1],D[1]);
   raise(D[0]*E1+D[1]*E0-V[0]-V[1],D[0]+D[1]);
   for(int j=0;j<3;j++)past[j]=kk[j]+(te-tb)*sl[j];
   // Lower bound x(1-x)L over the full rectangle by clearing dt.
   Poly num=x*(1-x)*((L(left)-el)*dt-(L(left)-L(right))*(te-T[0]));
   debit[0]=num.at(0)/dt.at(0);debit[2]=num.at(2)/dt.at(2);
   Poly rem=num-Poly(debit[0],0,debit[2])*dt,w=Poly(0,1,0)*dt;
   debit[1]=100;
   for(int i=1;i<rem.d;i++)debit[1]=min(debit[1],rem.v[i]/w.v[i]);
   // Endpoint price lines, with a quadratic correction in probability.
   auto lowerprice=[&](int t,int j){return (price.price(t,j)-rates.surcharge(a,e,j))/double(S);};
   double q0=lowerprice(a,l),q1=lowerprice(a,r),z0=lowerprice(e-1,l),z1=lowerprice(e-1,r);
   Z low=S*10;
   for(int i=a*(N-r)/N;i<=min(M-1,(e-1)*(N-l)/N);i++){
     int j=i*K/M;
     low=min(low,b.W[i]+K*(price.v[j+1]-price.v[j]));
     if((i+1)*K/M>j && j+1<K)low=min(low,b.W[i]+K*(price.v[j+2]-price.v[j+1]));
   }
   assert(low>=0);
   double extra=low/double(S)*a/M*(x1-x0)*(x1-x0)/4;
   double qa[3]={q0,.5*(q0+q1)+extra,q1},qb[3]={z0,.5*(z0+z1)+extra,z1};
   array<Entry,3> out;
   for(int j=0;j<3;j++)out[j]={(kk[j]-qa[j])*S,(past[j]-qb[j])*S,debit[j]*S};
   left=next;
   return out;
 }
};
