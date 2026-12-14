"""Share rectangles across tests of one profile. Each price bound also depends on the test."""
from window_checks.window_strip import strips
from window_work import change,run

HEADER=r"""
   struct Saved {
     double kk[3],debit[3],past[3];
     int next,firstTest,priceTest=-1;
     array<Entry,3> priced;
   };
   inline static unordered_map<Z,Saved> cache;
   inline static unordered_map<Z,int> prefixes;
   inline static int test;
   inline static Z active,visited,ktotal,kcross,kw,prices;
   static int child(int parent,int e){
     return prefixes.emplace(Z(parent)*(M+1)+e,int(prefixes.size()+1)).first->second;
   }
   array<Entry,3> block(int a,int e,int node,bool quoted){
     visited++;
     active+=quoted;
     Z key=(Z(node)*(N+1)+l)*(N+1)+r;
     auto it=cache.try_emplace(key);
     auto &rec=it.first->second;
     double kk[3],debit[3];
     if(it.second){
       ktotal++;
       rec.firstTest=test;
"""
SPLIT=r"""
       left=next;
       rec.next=left;
       for(int j=0;j<3;j++){
         rec.kk[j]=kk[j];rec.debit[j]=debit[j];rec.past[j]=past[j];
       }
     }else{
       if(rec.firstTest==test)kw++;
       else{kcross++;rec.firstTest=test;}
       left=rec.next;
       for(int j=0;j<3;j++){
         kk[j]=rec.kk[j];debit[j]=rec.debit[j];past[j]=rec.past[j];
       }
     }
     if(!quoted)return {};
     if(rec.priceTest==test)return rec.priced;
     rec.priceTest=test;prices++;
"""
VISIT=r"""
   vector<int> node(cuts.size());
   for(int k=1;k<int(cuts.size());k++)node[k]=BW::child(node[k-1],cuts[k]);
   for(int h=1;h<int(knots.size());h++){
     // The first strip has one positive choice. The next strip starts at
     // one again, since both endpoint charges constrain that choice.
     int r=knots[h];
     BW tube(grid,price0,rates,max(1,knots[h-1]),r);
     out.rectangles+=cuts.size()-1;
     auto used=[&](int k){
       int a=cuts[k-1],e=cuts[k];
       if(special && e*(S/M)<=q0)return r==N && e*(S/M)>b.qs;
       return r<=cap(a);
     };
     int last=int(cuts.size())-1;
     while(last && !used(last))last--;
     for(int k=1;k<=last;k++){
       strips[h].push_back(tube.block(cuts[k-1],cuts[k],node[k],used(k)));
     }
   }
"""
REPLAY=r"""
   string filename(argv[2]);
   int profile=stoi(filename.substr(filename.rfind("profile")+7));
   int step=0,num=0;
   Z lift=0,slack=0,total=0,nO=0,nD=0;
   for(const auto &row:candidates)if(row[0]==profile&&row[1]==q0){
     assert(row[2]==q1);
     step=row[3];num=row[4];total=row[5];nO=row[6];nD=row[7];lift=row[8];slack=row[9];
   }
   assert(step>0 && num>0);
   BW::test=t;
   BW::active=BW::visited=BW::ktotal=BW::kcross=BW::kw=BW::prices=0;
   const Z goal=baseline?999598300:999999115;
   const Z rest=b.base+b.prefix+c.cost;
   auto O=path.prepare(false,step,num,2);
   auto D=path.prepare(true,step,num,2);
   assert(nO==O.coeff.size() && nD==D.coeff.size() && total==O.rectangles+D.rectangles);
   assert(O.solve(lift)<=0);
   Z ub=rest+lift+Z(ceil(D.solve(lift)));
   assert(goal-ub==slack && slack>=0);
   cout<<n<<" "<<q0<<" "<<total<<" "<<BW::active<<" "<<BW::visited<<" "
       <<BW::ktotal<<" "<<BW::kw<<" "<<BW::kcross<<" "<<BW::prices
       <<" "<<nO+nD<<" "<<slack<<endl;"""


def program(rows):
    code='#include <unordered_map>\n'+strips(8,[16])
    code=change(code,' array<Entry,3> block(int a,int e){',HEADER)
    code=change(code,'double sl[3]={},kk[3]={},debit[3]={};','double sl[3]={};')
    code=change(code,'   // Endpoint price lines,',SPLIT+'   // Endpoint price lines,')
    code=change(code,'   left=next;\n   return out;', '   rec.priced=out;\n   return out;')
    start=code.index('   for(int h=1;',code.index('   vector<vector<array<BW'))
    end=code.index('   for(int k=int(cuts.size())-1;',start)
    code=code[:start]+VISIT+code[end:]
    table='static const Z candidates[][10]={\n'+',\n'.join('{'+','.join(map(str,row))+'}' for row in rows)+'};\n'
    code=change(code,'  KGrid e(b);',table+'  KGrid e(b);BW::cache.clear();BW::prefixes.clear();')
    start=code.index('   constexpr int step=8;')
    end=code.index('\n  }',start)
    return code[:start]+REPLAY+code[end:]
