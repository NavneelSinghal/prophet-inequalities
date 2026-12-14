// Standalone verifier for the small-weight clock inequality.
// Compile with g++ -std=c++17 -O3 check_small.cpp -o check_small
// All bounds are integers in units of S^(-1). No floating-point arithmetic.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <climits>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using I = long long;
using Z = __int128_t;
constexpr I S=10000000000000LL;
constexpr I gL=7453*(S/10000), gU=7456*(S/10000);
constexpr I c=145*(S/100);
constexpr I d=S/10; // upper bound for the largest weight
constexpr int n=500, R=14, N=n*R, m=4000;
constexpr I step=S/2000;
constexpr int bins=1600;
static_assert(S%m==0 && S%10000==0 && n<=2500 && R<=20);
I fit(Z x) {assert(x>=0 && x<=LLONG_MAX); return I(x);}
I ceildiv(Z x, I y) {assert(x>=0 && y>0); return fit((x+y-1)/y);}
I hi(I x,I y) {return ceildiv(Z(x)*y,S);}
I lo(I x,I y) {assert(x>=0 && y>=0); return fit(Z(x)*y/S);}
I up(I x,I y) {return ceildiv(Z(x)*S,y);}
I dn(I x,I y) {assert(x>=0 && y>0); return fit(Z(x)*S/y);}
I pl(I g,I t) {return dn(g,S-lo(g,t));}
I pu(I g,I t) {return up(g,S-hi(g,t));}
I el[N+1],eu[N+1],tl[N+1],tu[N+1],wl[N],wu[N],ru[N],asup[N];
I upper[bins+1][N+1];
I cell[N];
void initial() {
    I coeff=24LL*n*n*n*n;
    I cl=coeff-24LL*n*n*n+12LL*n*n-4LL*n, cu=cl+1;
    el[0]=eu[0]=S;
    for(int i=1;i<=N;++i) {
        el[i]=fit(Z(el[i-1])*cl/coeff);
        eu[i]=ceildiv(Z(eu[i-1])*cu,coeff);
        tl[i]=max(0LL,S-ceildiv((n+i)*eu[i],n));
        tu[i]=S-(n+i)*el[i]/n;
    }
    for(int i=0;i<N;++i) {
        wl[i]=max(0LL,pl(gL,tl[i+1])-pu(gL,tu[i]));
        wu[i]=pu(gU,tu[i+1])-pl(gU,tl[i]);
    }
}

void bound_product() {
    for(int i=0;i<N;++i) {
        I x=i*S/n, y=(i+1)*S/n;
        I u=min(S,hi(d,y));I h=S/2+ceildiv(u,3)+ceildiv(hi(u,u),6);
        I t=i<n?hi(y,eu[i+1]):hi(x,eu[i]);
        ru[i]=hi(t,h);
    }
}
// Uniform lower bound on D(r,z) over disjoint grid intervals.
I loss(int k,int j) {
    int b=j-k-n;
    I val=b*(b<0?eu[k]:el[k])+n*el[j];
    return max(0LL,val/j);
}
I build() {
    // For each r row, subtract the upper bound on Z(t) through column j
    // from the unrestricted upper bound on Z(t).
    I acc[N]={};
    int reached[N]={};
    for(int i=0;i<N;++i) {
        I top=-10000*S;
        for(int j=0;j<N;++j) {
            I dist=i<j?loss(i+1,j):i>j?loss(i,j+1):0;
            I h=100*min(S,dist);
            top=max(top,ru[j]-h);
            cell[j]=top;
        }
        asup[i]=max(top,R*eu[N]);
        for(int j=1;j<N;++j) {
            if(reached[j]==bins) continue;
            acc[j]+=lo(wl[i],asup[i]-cell[j]);
            while(reached[j]<bins && (reached[j]+1)*step<acc[j]) {
                upper[++reached[j]][j]=tu[i+1];
            }
        }
    }
    // Add the r tail and the finite-cell upper sums.
    I bound=pu(gU,S)-pl(gU,tl[N]);
    for(int i=0;i<N;++i) bound+=hi(wu[i],asup[i]);
    for(int l=1;l<=bins;++l) upper[l][N]=S;
    for(int j=1;j<N;++j) {
        while(reached[j]<bins) upper[++reached[j]][j]=S;
    }
    return bound;
}
pair<I,I> B(int l) {
    // z in (0,1/n] gives at most (1-nu)_+, absorbed at j=1.
    I *v=upper[l];
    v[1]=max(v[1],ceildiv(S,n));
    // Lines (v[j]-u)*n/j have increasing slopes. Build their upper hull.
    vector<int> hull;
    for(int j=1;j<=N;++j) {
        while(hull.size()>=2) {
            int b=hull.back(), a=hull[hull.size()-2];
            if(Z(b*v[a]-a*v[b])*(j-b)<Z(j*v[b]-b*v[j])*(b-a)) break;
            hull.pop_back();
        }
        hull.push_back(j);
    }
    I lambda=hi(hi(c,gU),d);
    I sum=0, plain=0;
    size_t p=0;
    for(int k=0;k<m;++k) {
        I u=k*(S/m);
        while(p+1<hull.size()) {
            int a=hull[p], b=hull[p+1];
            if(b*(v[a]-u)>a*(v[b]-u)) break;
            ++p;
        }
        int j=hull[p];
        I w=min(S-u,ceildiv(n*max(0LL,v[j]-u),j));
        plain+=w;
        sum+=up(w,S-hi(lambda,u+S/m));
    }
    return {ceildiv(plain,m),ceildiv(sum,m)};
}

I estimate(I A,I eps,pair<I,I> integrals) {
    auto endpoint=[&](I x, I integral) {
        I numerator=hi(hi(hi(c,c),hi(gU,gU)),integral)-lo(c,S-gU);
        return numerator>=0?up(numerator,S-hi(c,x)):-dn(-numerator,S-lo(c,x));
    };
    return A-eps+max(endpoint(0,integrals.first),endpoint(d,integrals.second));
}
int main() {
    initial();
    bound_product();
    I A=build();
    I maxB=up(S/2,S-hi(hi(c,gU),d));
    I worst=estimate(A,bins*step,{S/2,maxB});
    I eps=bins*step;
    for(int l=1;l<=bins;++l) {
        I e=(l-1)*step;
        I x=estimate(A,e,B(l));
        if(x>worst) {worst=x; eps=e;}
    }
    assert(worst<-S/10000);
    cout<<"PASS   scale "<<S<<", integral bound "<<A<<", worst bound "<<worst
        <<", lower endpoint "<<eps<<"\n";
}
