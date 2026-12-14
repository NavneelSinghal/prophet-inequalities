"""Construct the candidate subdivision in time and probability."""
from pathlib import Path
from window_checks.window_probability import trial
from window_work import change,run


def strips(step,nums,power=2):
    code=trial(step,nums,power)
    cpp=Path('tools/window_strip.cpp').read_text()
    code=change(code,'struct Path{',cpp+'\nstruct Path{')
    code=change(code,'  for(int j=1;j<=N;j++)row(j);','  // No dense K rows.')
    code=change(code,'Ktop(M*N),fx(M*N)','Ktop(),fx()')
    code=change(code,'base(M*N),loss(M*N)','base(),loss()')
    code=change(code,'grid(k),rates(k.b,c){','grid(k),rates(k.b,c),price0(c){')
    code=change(code,' PriceBounds rates;', ' PriceBounds rates; const Charge& price0;')
    start=code.index('  for(int i=0;i<M;i++)for(int j=1;j<=N;j++){')
    end=code.index('\n }',start)
    code=code[:start]+'''  for(int i=0;i<M;i++)prefixCost[i]=-c.price(i,N);
'''+code[end:]
    marker='   for(int k=int(cuts.size())-1;k>=1;k--){'
    code=code.replace(marker,'''   vector<vector<array<BW::Entry,3>>> strips(knots.size());
   for(int h=1;h<int(knots.size());h++){
     BW tube(grid,price0,rates,max(1,knots[h-1]),knots[h]);
     for(int k=1;k<int(cuts.size());k++){
       strips[h].push_back(tube.block(cuts[k-1],cuts[k]));
     }
   }
'''+marker,1)
    start=code.index('       for(int i=a;i<e;i++)v+=')
    end=code.index('\n       out.block.push_back',start)
    code=code[:start]+'''       if(e*(S/M)<=b.qs)for(int i=a;i<e;i++)v+=prefixCost[i]-liftZero;
       else {
         auto tail=strips.back()[k-1][2];
         v=s*.5*(tail.c+tail.d);
       }'''.replace('-liftZero','')+code[end:]
    start=code.index('     auto sample=[&](int j)')
    end=code.index('     assert(abs(out.x[c]',start)
    code=code[:start]+'''
     int c=0;
     for(int h=1;h<int(knots.size())&&knots[h]<=n;h++){
       int l=knots[h-1],r=knots[h];
       auto strip=strips[h][k-1];
       if(l>0){
          auto &prev=out.coeff.back();
          prev.c=max(prev.c,strip[0].c);
          prev.d=max(prev.d,strip[0].d);
          prev.l=min(prev.l,strip[0].l);
       }
       if(r>l+1){
         auto x=strip[1];
         out.coeff.push_back({x.c,x.d,x.l});c++;
       }
       auto z=strip[2];
       out.coeff.push_back({z.c,z.d,z.l});c++;
     }
''' +code[end:]
    code=change(code,' struct Data {',' struct Data { long long rectangles=0;')
    code=change(code,'     BW tube(grid,price0,rates,max(1,knots[h-1]),knots[h]);','     BW tube(grid,price0,rates,max(1,knots[h-1]),knots[h]); out.rectangles+=cuts.size()-1;')
    code=change(code,'     Z lo=0,hi=O.solve(0)>0?3000000:0;', '     cout<<" "<<(O.rectangles+D.rectangles); Z lo=0,hi=O.solve(0)>0?3000000:0;')
    return code.replace('O.block.front().cap','O.coeff.size()').replace('D.block.front().cap','D.coeff.size()')
