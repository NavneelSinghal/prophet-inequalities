"""Check all 196 window tests against their reference digest.

Run python3 -B tools/window_dp_preflight.py -j 3 from lean/.
Floating-point arithmetic proposes rectangles. Each accepted rectangle
passes interval checks at scale 2^50. Both recurrences use integers."""
from argparse import ArgumentParser
import json
from hashlib import sha256
from pathlib import Path
from time import perf_counter

from window_checks.window_strip_dp import dp
from window_work import change, run, work, write

fields = ("q0 kernel ordinary slack proposed_slack raw prices visited active "
          "endpoint_keys interior_knots price_cells coefficient_tests "
          "ordinary_cols distinguished_cols blocks forced inner right_checks "
          "max_width moved carry_same pre_steps").split()

def measured(rows):
    s=dp(rows)
    s=change(s,'namespace Proof {', '''#include <unordered_set>
namespace Proof {
static unordered_set<Z> evals;
static Z interior=0, pricecells=0, tested=0, accepted=0, inside=0,
         rightchecks=0, maxwidth=0, advances=0, stays=0, forced=0, presteps=0;
''')
    s=change(s,
        '  auto frac=I::frac;', '''  maxwidth=max(maxwidth,Z(n));
  advances+=next>left; stays+=next==left;
  interior+=n-1;
  for (int k : {left,right}) evals.insert((Z(k)*(N+1)+l)*(N+1)+r);
  auto frac=I::frac;''')
    s=change(s,'if(p.v[i].lo<(strict?1:0))return false;',
             'if(p.v[i].lo<(strict?1:0))return false;\n  tested+=p.d+1;')
    # Only final successful controls would be given to the Lean checker.
    s=change(s,'   P off=coeff(offset,bump);','   tested=accepted;\n   P off=coeff(offset,bump);')
    s=change(s,'  Z bump=0;', '  accepted=tested;\n  Z bump=0;')
    s=change(s,'     low=min(low,b.W[i]+K*','     Proof::pricecells++;\n     low=min(low,b.W[i]+K*')
    s=change(s,'   BW::test=t;', '''   BW::test=t;
   Z previous=Proof::evals.size();
   Proof::advances=Proof::stays=Proof::maxwidth=Proof::interior=Proof::pricecells=0;
   Proof::tested=Proof::accepted=Proof::inside=Proof::rightchecks=Proof::forced=Proof::presteps=0;''')
    s=change(s,'if(b.cap<0){A.back()+=','if(b.cap<0){Proof::forced++; Proof::presteps+=s; A.back()+=')
    s=change(s,'       X Aa=0,Ha=0,Am=0,Hm=0;', '''       X Aa=0,Ha=0,Am=0,Hm=0,prevA=0,prevF=0;
       assert(A[0]==0 && F[0]==0);''')
    # The original solve() compares top and middle. Check the finish
    # comparisons explicitly too, including the affine extension past a cap.
    s=change(s,'         X Ab=A[j],Fb=F[j];','''         X Ab=A[j],Fb=F[j];
         assert(dx>0 && r>=0);
         assert(prevA - dx*be*prevF <= Ab);
         assert(prevA - (r+dx)*be*prevF <= Ab-r*be*Fb);
         assert(!right[j] || prevA <= Ab+dx*be*Fb);
         prevA=Ab;prevF=Fb;
         Proof::inside+=s>1;
         Proof::rightchecks+=right[j]!=0;''')
    s=change(s,'   cout<<n<<" "<<q0<<" "<<BW::ktotal<<" "<<ord<<" "<<goal-ub<<" "<<slack<<" "<<raw<<endl;',
        '''   assert(ord<=0 && ub<=goal && Proof::advances+Proof::stays==BW::ktotal);
   cout<<n<<" "<<q0<<" "<<BW::ktotal<<" "<<ord<<" "<<goal-ub<<" "<<slack<<" "<<raw
       <<" "<<BW::prices<<" "<<BW::visited<<" "<<BW::active<<" "<<Proof::evals.size()-previous
       <<" "<<Proof::interior<<" "<<Proof::pricecells<<" "<<Proof::tested
       <<" "<<nO<<" "<<nD<<" "<<O.block.size()+D.block.size()<<" "<<Proof::forced
       <<" "<<Proof::inside<<" "<<Proof::rightchecks<<" "<<Proof::maxwidth
       <<" "<<Proof::advances<<" "<<Proof::stays<<" "<<Proof::presteps<<endl;''')
    return s

def main(args):
    if not __debug__:raise SystemExit("Assertions required")
    start=perf_counter()
    rows=[list(map(int,l.split())) for l in Path('inputs/secretary/windows/strip-candidates.txt').read_text().splitlines()]
    assert len(rows)==196
    code=measured(rows)
    table=run(code,'replay-strip-ledger',args.ids or None,args.j)
    result=[]
    for i,rs in table.items():
        expected=[r for r in rows if r[0]==i]
        for values,candidate in zip(rs,expected,strict=True):
            r=dict(zip(fields,values,strict=True))
            assert r["q0"]==candidate[1] and r["ordinary"]<=0 and r["slack"]>=0
            assert r["ordinary_cols"]==candidate[6] and r["distinguished_cols"]==candidate[7]
            result.append({"profile":i,**r})
    assert args.ids or len(result)==196
    if not args.ids:
        reference=work/'strip-dp-fe60d4b297.txt'
        output=[[r["profile"],*[r[f] for f in fields[:6]]] for r in result]
        rendered=''.join(' '.join(map(str,row))+'\n' for row in output)
        assert sha256(rendered.encode()).hexdigest()=='fe60d4b297a3c2eaaf4e65f933e1cea343e98267a500c570b304d259cb5a5272'
        if reference.exists():
            old=[list(map(int,l.split())) for l in reference.read_text().splitlines()]
            assert old==output
        else:
            write(reference,rendered)
        print("All 196 original integer outputs match.")
    total={f:sum(r[f] for r in result) for f in fields[6:] if f!="max_width"}
    total.update(rows=len(result),kernel=sum(r['kernel'] for r in result),
        max_width=max(r['max_width'] for r in result),max_ordinary=max(r["ordinary"] for r in result),
        min_slack=min(r["slack"] for r in result),max_kernel_row=max(r["kernel"] for r in result))
    print(json.dumps(total,sort_keys=True))
    text=json.dumps(dict(code_sha256=sha256(code.encode()).hexdigest(),total=total,rows=result),
                    indent=2,sort_keys=True)+"\n"
    dest=work/("window-dp-counts-"+sha256(text.encode()).hexdigest()[:12]+".json")
    write(dest,text)
    print(dest,round(perf_counter()-start,2),"seconds including compilation")

if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("-j",type=int,default=3)
    p.add_argument("ids",nargs="*",type=int)
    main(p.parse_args())
