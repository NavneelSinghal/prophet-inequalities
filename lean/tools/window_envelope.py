"""Bound the lower profile using two secants on each interval."""
from argparse import ArgumentParser
from window_work import change,run,source
from window_checks.window_blocks import improved

CERT=r"""
 static constexpr Z V=10000000000000LL;
 // Mean of the reciprocal of the linear interpolation of 1/u and 1/v.
 // Pairing symmetric points gives a geometric sum in z=((u-v)/(u+v))^2.
 static Z meanUpper(Z u,Z v){
  assert(g<=u && g<=v && u<=3*S && v<=3*S);
  auto ceilPos=[](X a,X b){assert(a>=0 && b>0 && a/b<9000000000000000000LL);return Z((a+b-1)/b);};
  Z z=ceilPos(X(V)*(u-v)*(u-v),X(u+v)*(u+v));
  assert(0<=z && z<V);
  Z h=ce(X(V)*V,(2*ORDER+1)*(V-z));
  for(int j=ORDER-1;j>=0;j--)h=ce(V,2*j+1)+ce(X(h)*z,V);
  return ceilPos(2*X(u)*v*h,X(u+v)*V);
 }
 array<Z,H+1> cum{};
 int ca=-1,cb=-1,bad=-1;
 void prepare(){
  for(int i=1;i<=H;i++)cum[i]=cum[i-1]+(M/H)*meanUpper(U[i-1],U[i]);
 }
 bool area(int i,Z v,int a,int b)const{
  constexpr int h=M/H;
  if(a<0||b>H||a>=b||a*h>i||i>b*h)return false;
  Z sum=cum[a]+(i-a*h)*meanUpper(U[a],v)+(b*h-i)*meanUpper(v,U[b])+cum[H]-cum[b];
  return sum<=M*S;
 }
 // If a known lower bound at k exceeds the upper reciprocal chord
 // through the tested point and an old upper ordinate, reject it.
 bool clash(int i,Z v,int k,int a)const{
  int t=k*(M/H);
  if(k<0||k>H)return false;
  if(i==t)return v<L[k];
  if(a<0||a>H)return false;
  int p=a*(M/H);
  if(t<min(i,p)||t>max(i,p)||p==i)return false;
  return X(L[k])*(X(abs(t-i))*v+X(abs(t-p))*U[a])>X(abs(i-p))*v*U[a];
 }
"""

def program(order):
    code = improved(source('verify.cpp'),6)
    code = change(code,' bool envelope(int i,Z val,bool impose=false){',
                  CERT.replace('ORDER',str(order))+'\n bool envelope(int i,Z val,bool impose=false){')
    code = change(code,'  int q=1;Z last=0;', '''  if(report){
    ca=-1;cb=-1;bad=-1;
    for(int q=0;q<pts;q++)if(a[q]==i){
     ca=q==0?0:a[q-1]/h;cb=q+1==pts?H:a[q+1]/h;
    }
  }
  int q=1;Z last=0;''')
    code = change(code,'   if(z<L[j])return false;','   if(z<L[j]){if(report)bad=j;return false;}')
    code = change(code,'struct Profile{','struct Profile{ bool report=false;')
    code = change(code,'  for(int j=M;j>=1;j--){','''  P.prepare();
  Z inherited=0,clash=0,area=0,fallback=0;
  for(int j=M;j>=1;j--){''')
    code = change(code,'   for(int k=0;k<16;k++){','   Z previous=l;for(int k=0;k<16;k++){')
    code = change(code,'   L[j-1]=l;assert(l<=U[j-1]);','''   L[j-1]=l;assert(l<=U[j-1]);
   if(l==previous){inherited++;continue;}
   // Search diagnostics. Only the resulting witnesses are needed for replay.
   P.report=true;
   assert(!P.envelope(j,l));
   P.report=false;
   if(P.bad>=0 && (P.clash(j,l,P.bad,P.ca)||P.clash(j,l,P.bad,P.cb)))clash++;
   else if(P.area(j,l,P.ca,P.cb))area++;
   else fallback++;
''')
    code=change(code,'  array<Z,M+1> cost{};', '''  cout<<0<<" "<<inherited<<" "<<clash<<" "<<area<<" "<<fallback<<endl;
  exit(0);
  array<Z,M+1> cost{};''')
    return code


def check(order,ids,workers):
    # This profile-only check emits one record even when there are
    # multiple price schedules. The runner expects one per schedule.
    code=program(order)
    code=change(code,'struct Profile{','int copies=0; struct Profile{')
    code=change(code,'  cout<<0<<" "<<inherited','  for(int i=0;i<copies;i++)cout<<0<<" "<<inherited')
    code=change(code,'  Bounds b;b.build','  assert(proof>>copies); Bounds b;b.build')
    res=run(code,f'replayEnvelope{order}',ids,workers)
    stats=[sum(rs[0][j] for rs in res.values()) for j in range(4)]
    print('order',order,'inherited, split conflict, two secants, fallback:',stats)
    assert sum(stats)==len(res)*4000
    return stats


if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('ids',type=int,nargs='*')
    args.add_argument('-j',type=int,default=8)
    args.add_argument('--order',type=int,default=5)
    a=args.parse_args()
    check(a.order,a.ids or None,a.j)
