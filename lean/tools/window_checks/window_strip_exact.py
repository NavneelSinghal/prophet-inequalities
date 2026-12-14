"""Check proposed rectangles for the kernel and debit with outward rounding at scale 2^50."""
from pathlib import Path
from window_checks.window_strip_share import program
from window_work import change,run


def exact(rows):
    code=program(rows)
    poly=code[code.index('struct Poly {'):code.index('struct Triple {')]
    poly=poly[:poly.index(' double at(')]+poly[poly.index(' friend Poly'):]
    poly=poly.replace('Poly','IntervalPoly').replace('double','I')
    cert=Path('tools/window_strip_exact.cpp').read_text().replace('using P=IntervalPoly;',poly+'\nusing P=IntervalPoly;')
    code=change(code,'struct BW {',cert+'\nstruct BW {')
    code=change(code,'   for(int j=0;j<3;j++)past[j]=kk[j]+(te-tb)*sl[j];','')
    code=change(code,'       left=next;', '''
       if(!Proof::verify(grid,a,e,l,r,left,right,next,kk,sl,debit,past)){
         Proof::failed++;
         for(int j=0;j<3;j++)past[j]=kk[j]+(te-tb)*sl[j];
       }
       left=next;''')
    code=change(code,'   BW::test=t;', '''   BW::test=t;
   Proof::passed=Proof::failed=Proof::kfix=Proof::dfix=Proof::maxk=Proof::maxd=0;''')
    start=code.index('   assert(O.solve(lift)<=0);')
    end=code.index('<<endl;',start)
    return code[:start]+'''   Z ord=Z(ceil(O.solve(lift)));
   Z raw=ord>0?Z(ceil(O.solve(lift)*1.e9)):0;
   Z ub=rest+lift+Z(ceil(D.solve(lift)));
   assert(Proof::passed+Proof::failed==BW::ktotal);
   cout<<n<<" "<<q0<<" "<<BW::ktotal<<" "<<Proof::failed<<" "<<Proof::kfix<<" "
       <<Proof::dfix<<" "<<Proof::maxk<<" "<<Proof::maxd<<" "<<ord<<" "<<goal-ub<<" "<<slack<<" "<<raw'''+code[end:]
