"""Affine lower bounds on the price integral over a time block.

Given x = j/N, y = 1-x, P(t) = integral from y to 1 of Z(t*v) dv.
A slope jump d at z in Z contributes d*z^2/t^3 to P'' precisely
when ty < z < t. For t in (l,h) take positive jumps from (l*y,h)
and negative jumps only from [h*y,l]. The resulting upper bound on
P'' times max (t-l)*(h-t)/2 bounds the chord error on the grid.
Endpoint lower approximations from Charge::price suffice for the chord.

The DP uses the resulting lower bounds in the subtracted price term.
"""
from window_work import change, run
from window_checks.window_time import coarse, fast

PRICE = r"""
struct PriceBounds {
 // Positive/negative prefixes of d*z^2 in units of S*M^2*K^2.
 array<X,M+1> wp{},wn{};
 array<X,K+1> lp{},ln{};
 array<Z,M+1> posW{};
 array<Z,K+1> posL{};
 PriceBounds(const Bounds& b,const Charge& c){
   for(int i=1;i<M;i++){
     X d=X(b.W[i]-b.W[i-1])*i*i*K*K;
     posW[i]=posW[i-1]+max(0LL,b.W[i]-b.W[i-1]);
     wp[i]=wp[i-1]+max(X(0),d);
     wn[i]=wn[i-1]+min(X(0),d);
   }
   for(int i=1;i<K;i++){
     X d=X(c.v[i+1]-2*c.v[i]+c.v[i-1])*K*i*i*M*M;
     posL[i]=posL[i-1]+max(0LL,(c.v[i+1]-2*c.v[i]+c.v[i-1])*K);
     lp[i]=lp[i-1]+max(X(0),d);
     ln[i]=ln[i-1]+min(X(0),d);
   }
 }
 // Return a constant surcharge in units of S for the whole chord on
 // indices [a,e). No summation over the block or over profile knots.
 Z surcharge(int a,int e,int j)const{
   int h=e-1;
   if(h<=a+1 || j==0)return 0;
   // For t<1/M both components are affine, so t^-3 can always be
   // replaced by (M/max(1,a))^3 when the upper numerator is positive.
   int l=max(1,a);
   X d=wp[h-1]-wp[a*(N-j)/N]+lp[(h*K-1)/M]-lp[a*(N-j)*K/(M*N)];
   if(d==0)return 0;
   int w0=max(0,(h*(N-j)-1)/N);
   int p0=max(0,(h*(N-j)*K-1)/(M*N));
   if(w0<a)d+=wn[a]-wn[w0];
   if(p0<a*K/M)d+=ln[a*K/M]-ln[p0];
   if(d<=0)return 0;
   Z maxerr=ce(d*((h-a)*(h-a)/4),Z(2)*M*K*K*l*l*l);
   // Each positive jump contributes a hinge (tv-z)_+ whose chord
   // defect at t is bounded by v*(t-l)*(h-t)/(h-l), in real units.
   // Integrating v keeps this alternative small for short price tails.
   Z pos=posW[h-1]-posW[a*(N-j)/N]+posL[(h*K-1)/M]-posL[a*(N-j)*K/(M*N)];
   return min(maxerr,ce(X(pos)*j*(2*N-j)*((h-a)*(h-a)/4),Z(2)*N*N*M*(h-a)));
 }
};
"""

OLD = r"""       double slope=s==1?0.:(base[last]-base[first])/double(s-1);
       double c0=base[first];
       Z L=grid.fx[first];
       for(int i=a+1;i<e;i++){
         c0=max(c0,base[i*N+j-1]-slope*(i-a));
         L=min(L,grid.fx[i*N+j-1]);
       }"""
NEW = r"""       double slope=s==1?0.:(base[last]-base[first])/double(s-1);
       double c0=base[first];
       Z L=grid.fx[first];
       if(usePrice){
         // Keep the pilot's dense upper bound for K alone, to isolate
         // the effect of replacing the price part with its affine bound.
         Z ka=ce(j*grid.Ktop[first],N), ke=ce(j*grid.Ktop[last],N);
         Z err=0;
         for(int i=a+1;i<e;i++){
           int id=i*N+j-1;
           Z ki=ce(j*grid.Ktop[id],N);
           err=max(err,(ki-ka)*(s-1)-(ke-ka)*(i-a));
           L=min(L,grid.fx[id]);
         }
         if(s>1)c0+=err/double(s-1);
         c0+=rates.surcharge(a,e,j);
       }else{
         for(int i=a+1;i<e;i++){
           c0=max(c0,base[i*N+j-1]-slope*(i-a));
           L=min(L,grid.fx[i*N+j-1]);
         }
       }"""


def patch(code,compare=False,coarse_prefix=False):
    code=change(code, 'struct Path{', PRICE+'\nstruct Path{')
    code=change(code, 'grid(k){', 'grid(k),rates(k.b,c){')
    code=change(code, ' const KGrid& grid;', ' const KGrid& grid;\n PriceBounds rates;')
    code=change(code, 'double coarse(bool special,int step, double lift)const{',
                'double coarse(bool special,int step, double lift,bool usePrice=true)const{')
    code=change(code, OLD, NEW)
    prefix='for(int i=a;i<e;i++)A[N]+=(i*(S/M)<b.qs?prefixCost[i]:base[i*N+N-1])-lift;'
    if coarse_prefix:
        code=change(code,prefix,'''if(usePrice){
         A[N]+=s*(.5*(prefixCost[a]+prefixCost[e-1])+rates.surcharge(a,e,N)-lift);
         if(a*(S/M)>=b.qs)for(int i=a;i<e;i++)A[N]+=grid.Ktop[i*N+N-1];
       }else{''' +prefix+'}')
    if compare:
        marker='    double ord=path.coarse(false,step,lift);'
        code=change(code,marker,'''    double oldord=path.coarse(false,step,lift,false);
    double oldd=path.coarse(true,step,lift,false);
    cout<<" "<<Z(ceil(oldord/M))<<" "<<Z(ceil((oldd-stdD)/M+lift));
'''+marker)
    return code
