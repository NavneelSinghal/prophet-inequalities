"""Apply the subdivision and interval bounds for the Lean price certificate."""
from window_work import change


PIECES=r'''
 // Parameterize the two intervals in the lower gap coordinates
 // x in [d,a] and [a,b]. Actual lengths can only be larger.
 // Use both factors separately. 1-exp(-ell*s) is increasing and concave.
 // On a piece not crossing M, the lower clock bound is affine.
 // For each choice of error branch the unrounded jump bound is convex.
 // Do not clip negative endpoint estimates for 1-jump before interpolating.
 I integral(Z K,Z M,Z V,Z sa)const{
   const Z rem=pos(K-dn(ell,a));
   const Z cap=ce(up(L,rem),2);
   Z mass=0,area=0;
   for(int right=0;right<2;right++){
     Z l=right?a:d, end=right?b:a;
     if(end==l)continue;
     auto clock=[&](Z x){return right ? sa+pos(x-max(M,a)) : sig(x,M);};
     auto gain=[&](Z s){
       Z y=dn(s,ell),z=y+p2(y)/2+p3(y)/6;
       return lo(z,S+z);
     };
     Z split=clamp(M,l,end);
     Z knot=right ? max(M,a)+lo(pos(ce(A,2)-dn(den,sa)),den)
                  : fl(2*(A*(S+Q)+2*S*M),5*S+Q);
     Z pts[40]={l,split,end,end,end};
     int size=3;
     if(detail>=1)pts[size++]=clamp(knot,l,end);
     if(!right && detail>=2)pts[size++]=clamp(M+dn(ce(V-a,4),S+Q)/2,l,end);
     if(detail>=3){
       int n=detail-1;
       for(int i=1;i<n;i++)pts[size++]=split+(end-split)*i/n;
     }
     sort(pts,pts+size);
     for(int j=1;j<size;j++){
       Z x=pts[j-1], y=pts[j], w=y-x;
       if(!w)continue;
       cur.pieces++;
       Z s0=clock(x),s1=clock(y),mult=S;
       if(right){
         // If sa>0 then M<a and t/(sa+h*t) increases in t.
         // Otherwise zero is always a lower bound for the multiplier.
         Z e=dn(tau,s1);
         Z r=hi(y-a,h); // upper bound on the fractional position
         r=up(H,r);
         mult=(detail>=2 && sa>0 && e>r) ? p2(S-hi(r,e)) : 0;
       }
       Z u=S+dn(mult,gain(s0))/2,v=S+dn(mult,gain(s1))/2;
       auto value=[&](Z p,Z s,bool useCap){
         Z jump;
         if(right)jump=hi(rem+up(L,pos(ce(A,2)-dn(s,den))),den);
         else {
           Z err=useCap ? cap : ce(up(m2(L),pos(ce(V-a,4)-s)),2);
           jump=rem+err+up(L,pos(A-p/2-s));
         }
         return dn(q,S-jump);
       };
       // Integrate the product of two lines, with weights 1 and 1-t.
       Z mass0=0,area0=0;
       for(int branch=0;branch<=(right?0:1);branch++){
         Z P=value(x,s0,branch),Qv=value(y,s1,branch);
         Z c0=dn(P,u),c1=dn(P,v)+dn(Qv,u),c2=dn(Qv,v);
         Z m=pos(fl(2*c0+c1+2*c2,6));
         Z i=pos(fl(3*c0+c1+c2,12));
         Z m0=dn(w,m);
         mass0=max(mass0,m0);
         area0=max(area0,dn(b-y,m0)+dn(w,dn(w,i)));
       }
       mass+=mass0;area+=area0;
     }
   }
   return {mass,area};
 }
'''

STATS=r'''
struct Stats{
 Z it=0,pieces=0,grids=0;
 void add(Stats s){it+=s.it;pieces+=s.pieces;grids+=s.grids;}
};
Stats cur,ok;
int detail=1,rounds=12;
Z limit=2000000;
'''

def program(src):
    src=change(src,"struct Param{",STATS+"\nstruct Param{")
    src=change(src," bool closes(int dep)const{",PIECES+"\n bool closes(int dep)const{")
    src=change(src,"for(int it=0;it<12;it++){","for(int it=0;it<rounds;it++){cur.it++;")
    a=src.index("     Z ml=0,il=0;")
    b=src.index("     if(m>up(c,W)",a)
    src=src[:a]+'''     cur.grids++;
     I ints=integral(K,M,V,sa);
     Z m=ints.l;
     area=max({area,ints.h,dn(tau,p2(m))/2});
'''+src[b:]
    src=change(src,' Param p(r);',' cur={}; Param p(r);')
    src=change(src,'if(p.closes(dep)){leaves++;return true;}',
               'if(p.closes(dep)){ok.add(cur);leaves++;return leaves<=limit;}')
    src=change(src,'int main(){','int main(int argc,char** argv){detail=atoi(argv[1]);rounds=atoi(argv[2]);')
    return change(src,' return pass?0:1;',r''' cout<<"rounds "<<ok.it<<" integrals "<<ok.grids<<" pieces "<<ok.pieces<<endl;
 return pass?0:1;''')


def count(code):
    code=change(code,"Z fl(Z x,Z y){","Z floors=0;\nZ fl(Z x,Z y){floors++;")
    # Two square comparisons replace the sqrt search. Include the
    # comparisons as two arithmetic operations, even without division.
    code=change(code,"Z root(Z a){","Z root(Z a){Z old=floors;")
    code=change(code,"else h=m;}return l;}", """else h=m;}
 assert(l*l<=a*S && a*S<(l+1)*(l+1));floors=old+2;return l;}""")
    code=change(code,"   ell=logLower(w);","   Z setup=floors;ell=logLower(w);")
    code=change(code,"   Vcap=min(Vmax,","   floors=setup;Vcap=min(Vmax,")
    code=change(code,"     if(forbidden(y)){","     Z trial=floors;if(forbidden(y)){")
    code=change(code,"       Kcap=min(Kcap,", "       floors=trial;assert(forbidden(y));Kcap=min(Kcap,")
    code=change(code,"Stats cur,ok;", "Stats cur,ok;Z finalWork=0,partWork=0,integralsWork=0;")
    code=change(code,"     I ints=integral(K,M,V,sa);", """     Z base=floors;
     I ints=integral(K,M,V,sa);
     partWork+=floors-base;""")
    code=change(code," cur={}; Param p(r);"," cur={}; floors=partWork=0;Param p(r);")
    code=change(code,"ok.add(cur);","ok.add(cur);finalWork+=floors;integralsWork+=partWork;")
    return change(code," return pass?0:1;",r''' cout<<"scaled floors and ceils incl. 2 per root "<<finalWork
 <<" of which integrals "<<integralsWork<<endl;
 return pass?0:1;''')


def inherit(code):
    code=change(code,"struct Param{",r'''
struct State {
 Z r=0,area=0,M=Vmax,V=Vmax,K=Vmax;
};
int keep=1;
struct Param{
 State sent; Stats prefix; Z work=0,part=0;
''')
    code=change(code,"bool closes(int dep){","bool closes(int dep,State in){")
    code=change(code,"   Z r=0,area=0,M=Mcap,V=Vcap,K=Kcap;",r'''   sent=in;
   Z r=in.r,area=in.area,M=min(in.M,Mcap),V=min(in.V,Vcap),K=min(in.K,Kcap);
   if(r>W||area>up(up(c,W),H))return true;''')
    code=change(code,"     r=max(r,nr);",r'''     r=max(r,nr);
     if(it+1==keep){
       sent={r,area,M,V,K};
       prefix=cur;work=floors;part=partWork;
     }''')
    code=change(code,"bool visit(Box r,int dep=0){","bool visit(Box r,int dep=0,State st={}){")
    code=change(code,"if(p.closes(dep))","if(p.closes(dep,st))")
    code=change(code," return visit(r,dep+1)&&visit(b,dep+1);",r''' ok.add(p.prefix);finalWork+=p.work;integralsWork+=p.part;
 return visit(r,dep+1,p.sent)&&visit(b,dep+1,p.sent);''')
    code=change(code,"means=atoi(argv[8]);","means=atoi(argv[8]);keep=atoi(argv[9]);")
    return code


def grid(src):
    code=program(src)
    code=change(code,"int detail=1,rounds=12;", """int detail=1,rounds=12,means=0;
Z wt[5]={6,8,4,2,1};""")
    code=change(code," Z wt[5]={3,2,2,2,1};","")
    code=change(code,"rounds=atoi(argv[2]);","rounds=atoi(argv[2]); for(int i=0;i<5;i++)wt[i]=atoi(argv[i+3]); means=atoi(argv[8]);")
    code=change(code,"bool closes(int dep)const{","bool closes(int dep){")
    code=inherit(count(code))
    code=change(code,'tau=tauFun(L).l;','tau=max(73531418LL,lo(W,logUpper(W)));')
    code=change(code,'den=dn(negexp(ce(L,2)),S+p2(ell)/32);','den=dn(root(q),S+p2(ell)/32);')
    # Only integrate a translated prefix of the actual gap. Each true point
    # then lies at exactly the nominal offset from the true left endpoint.
    code=change(code,'''         Z r=hi(y-a,h); // upper bound on the fractional position
         r=up(H,r);''','''         Z r=y-a;''')
    code=change(code,'   }\n }\n Z sig','   }\n   Mcap=min(Mcap,pos(Kcap-dn(pos(ell-w),a)));\n }\n Z sig')
    # One upper bound per whole interval. Use the error formula applied
    # to the lower clock irrespective of the alternative cap.
    code=change(code,'branch<=(right?0:1)','branch<=(right||!(means&1)?0:1)')
    code=change(code,'Z c0=dn(P,u)', '''if(P<0||Qv<0)continue;
         Z c0=dn(P,u)''')
    code=change(code,'M=min(M,up(z,V)+up(r,B)-lo(area,c));','M=min(M,pos(up(z,V)+up(r,B)-lo(area,c)));')
    low=code.index('     Z sd=sig(d,M),sa=sig(a,M);')
    high=code.index('     cur.grids++;',low)
    code=code[:low]+'''     Z hl=min(L,logUpper(z));
     K=min({K,hi(M,tau),pos(up(hl,V)+up(L-hl,min(B,V))-lo(area,c))});
     if(K<dn(ell,a))return true;
     if(means&2) M=min(M,pos(K-dn(pos(ell-w),a)));
     Z sd=sig(d,M),sa=sig(a,M);
     if(sa+pos(b-max(a,M))>S||sd>c)return true;
     if(bbound(V,z,hl,area))return true;
     if(alower(r,area))return true;
     if(contact(sa,density(K,sd,0,d,V),V))return true;
'''+code[high:]
    # The successful method needs one midpoint beyond the clock kink.
    code=change(code,'     if(nr<=r&&it>0)break;', '     if(nr<=r&&it>0&&it>=keep)break;')
    return code
