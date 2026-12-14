// Integer verifier for the partition bounds. Run with boxes.txt as standard input.
// Compile with g++ -std=c++17 -O3 -ftrapv check_large.cpp -o check_large
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include "polygon.hpp"
#include <iostream>
#include <limits>
using namespace std;
using I = long long;
using Z = __int128_t;
constexpr I S = poly::S, A = 74544034*(S/100000000), unit = S/1000000;
static_assert(S==100000000000000LL);
I down(Z n,I d) {
    assert(d>0);
    Z q=n/d-(n%d<0);
    assert(-LLONG_MAX<=q && q<=LLONG_MAX);
    return I(q);
}
I up(Z n,I d) { return -down(-n,d); }
I mullo(I x,I y) {return down(Z(x)*y,S);}
I mulhi(I x,I y) {return up(Z(x)*y,S);}
struct Band {I lo,hi;};
Band diff(Band x,Band y){return {x.lo-y.hi,x.hi-y.lo};}
Band scaled(I k,Band x){
    assert(k>=0);
    return {mullo(k,x.lo),mulhi(k,x.hi)};
}
Band table[9401];
void make_table(){
    // -log(1-u) at u=i/10000. Sum 1200 terms at scale 10^18.
    constexpr I M=1000000000000000000LL;
    for(int i=0;i<=9400;i++){
        I l=M,h=M,sl=0,sh=0;
        for(int j=1;j<=1200;j++){
            l=down(Z(l)*i,10000);
            h=up(Z(h)*i,10000);
            sl+=l/j;
            sh+=up(h,j);
        }
        // The tail is <= (.94)^1201/(1201*.06) < 10^(-18).
        table[i]={sl/(M/S),up(sh+1,M/S)};
    }
}
Band loss(I u){
    // -log(1-u), writing 1-u=(1-i/10000)(1-v), 0<=v<=1/600.
    assert(u>=0 && u<=94*(S/100));
    I i=u/(S/10000), base=i*(S/10000);
    Band a=table[i];
    I vl=down(Z(u-base)*S,S-base), vh=up(Z(u-base)*S,S-base);
    I l=vl,h=vh;
    for(int j=1;j<=5;++j){
        a.lo+=l/j;
        a.hi+=up(h,j);
        l=mullo(l,vl); h=mulhi(h,vh);
    }
    // The missing tail <= (1/600)^6 / (6*(1-1/600)) < 1/S.
    ++a.hi;
    return a;
}
struct Level { Band at,H; };
Level level(I mass,I length){
    assert(0<=mass && mass<=length && length>0);
    Band at={down(Z(mass)*A,length),up(Z(mass)*A,length)};
    Band H=loss(at.hi);
    H.lo=max(0LL,H.lo-4*(at.hi-at.lo)); // derivative of -log(1-u) < 4 on [0,A]
    return {at,H};
}
struct Node{
    I x,C;
    Band V,b,hb;
    // b is 1-V/c clipped to [0,A], hb = -log(1-b).
    Node(I position,I prefix,Z Y,I c):x(position),C(prefix){
        if(x==0){V=b=hb={0,0};return;}
        V={S-up(Y,x),S-down(Y,x)};
        assert(0<=V.lo && V.hi<=S);
        b={clamp(S-up(Z(V.hi)*S,c),0LL,A),
           clamp(S-down(Z(V.lo)*S,c),0LL,A)};
        hb={loss(b.lo).lo,loss(b.hi).hi};
    }
    Band R(const Level& t,I c)const{
        // x[V(H-hb)_+ - c(at-b)_+]. Clip by nonnegativity.
        if(x==0 || t.at.hi<=b.lo) return {0,0};
        Band a={mullo(V.lo,max(0LL,t.H.lo-hb.hi)),
                mulhi(V.hi,max(0LL,t.H.hi-hb.lo))};
        Band d={mullo(c,max(0LL,t.at.lo-b.hi)),
                mulhi(c,max(0LL,t.at.hi-b.lo))};
        return {mullo(x,max(0LL,a.lo-d.hi)),mulhi(x,max(0LL,a.hi-d.lo))};
    }
};
struct Problem {
    I B,c;
    vector<Node> a;
    struct Block { Level t; Band F; };
    Band reward(int i,int j,const Level& t)const{
        Band p=scaled(a[j].x-a[i].x,t.H);
        Band r=scaled(B,diff(a[j].R(t,c),a[i].R(t,c)));
        return {p.lo+r.lo,p.hi+r.hi};
    }
    I partition()const{
        int m=int(a.size())-1;
        I M=a[m].x;
        assert(M>=S && a[m].C==S);
        I cap=mulhi(S+B,mulhi(M,level(S,M).H.hi))-mullo(B,mullo(c,A));
        vector<I> dp(m+1,0);
        vector<Block> old(m+1),row(m+1);
        for(int j=1;j<=m;++j){
            for(int i=j-1;i>=0;--i){
                I len=a[j].x-a[i].x;
                Level t=level(a[j].C-a[i].C,len);
                Band F=reward(i,j,t);
                row[i]={t,F};
                I delta=0;
                if(j>i+1){
                    auto correction=[&](int k,const Block& previous){
                        I w=a[k+1].x-a[k].x;
                        Band u=reward(k,k+1,previous.t);
                        Band v=reward(k,k+1,t);
                        // F_previous(t) = F_current(t)-v.
                        I low=previous.F.lo-F.hi+v.lo;
                        return u.hi-v.lo-down(Z(w)*low,len-w);
                    };
                    delta=max({0LL,correction(j-1,old[i]),correction(i,row[i+1])});
                }
                I edge=F.hi+delta;
                if(j==m) edge=max(edge,mulhi(S-a[i].C,cap));
                dp[j]=max(dp[j],dp[i]+edge);
            }
            swap(row,old);
        }
        return dp[m];
    }
};
I readint(I low,I high){
    I n;
    if(!(cin>>n) || n<low || n>high) {cerr<<"Invalid data\n"; abort();}
    return n;
}
I readval(I low,I high){return readint(low,high)*unit;}
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    make_table();
    int count=0, strips=0, maxcells=0;
    I worst=-100*S, lastD=S/100, nextV=0, left=0, right=0;
    long long edges=0;
    while(cin>>ws && cin.peek()!=EOF){
        ++count;
        I d0=readval(10000,802000), d1=readval(10000,802000);
        I v0=readval(0,250000),v1=readval(0,250000);
        assert(d0<d1 && v0<v1);
        if(d0!=left){
            if(strips) assert(nextV+mulhi(right,right)<=(S/100) || nextV==0);
            ++strips;
            assert(d0==lastD);
            left=d0; right=lastD=d1;
            // v=sum of the squares of all weights except one maximum.
            assert(v1>=min({S/4,d1-mullo(d0,d0),mulhi(S-d0,S-d0)}));
        } else assert(d1==right && v1==nextV);
        nextV=v0;
        I B=readval(0,12000000), c=readval(500000,1000000);
        assert(B>=2*d1);
        int p=int(readint(1,1000)),n=int(readint(1,1000));
        vector<I> z(n),x,C;
        for(auto &s:z) s=readval(25000,22000000);
        poly::polygon(d1,v1,z,p,x,C);
        assert(int(x.size())==n+p+1);
        for(int j=0;j<17;++j){
            I s=readval(1000000,2048000000);
            assert(s>x.back());
            x.push_back(s); C.push_back(S);
        }
        int m=int(x.size())-1;
        maxcells=max(maxcells,m); edges+=m*(m+1)/2;
        Problem obj{B,c,{}};
        obj.a.emplace_back(0,0,0,c);
        Z Y=0;
        I first=0,second=0,prev=S;
        for(int j=1;j<=m;++j){
            I y=readval(0,1000000),w=x[j]-x[j-1];
            assert(y<=prev);
            prev=y;
            Y+=Z(w)*y;
            obj.a.emplace_back(x[j],C[j],Y,c);
            // (1+B) psi^*(By/(1+B)), with psi^*(u)=u-(1-u)loss(u).
            I u=up(Z(B)*y,S+B);
            I psi=u-mullo(S-u,loss(u).lo);
            first+=mulhi(w,mulhi(S+B,psi));
            // Integrate y^2(1-d0+2 v0 y/3)/(1-d0+2 v0).
            I nn=S-d0+up(Z(2*v0)*y,3*S);
            I fraction=up(Z(nn)*S,S-d0+2*v0);
            second+=mulhi(w,mulhi(mulhi(y,y),fraction));
        }
        I base=S-mulhi(A,c);
        I tau=2*(base-second);
        assert(tau>=0);
        I gap=obj.partition()+first-S-mullo(mullo(B,d0),base)-mullo(tau,v0);
        if(gap>=-4*(S/1000000)){
            cerr<<"Failed row "<<count<<" at "<<d0<<' '<<v0<<" bound "<<gap<<'\n';
            return 1;
        }
        worst=max(worst,gap);
    }
    assert(lastD==802*(S/1000));
    assert(nextV==0 || nextV+mulhi(right,right)<=(S/100));
    cout<<"PASS   strips "<<strips<<", rectangles "<<count<<", largest grid "<<maxcells
        <<", edges "<<edges<<"\nWorst upper bound in units of 1/"<<S<<": "<<worst<<'\n';
}
