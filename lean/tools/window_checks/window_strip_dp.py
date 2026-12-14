"""Compute both recurrences with integer bounds for the price on each strip."""
from pathlib import Path
from window_checks.window_strip_exact import exact
from window_work import change,run

PRICE=r"""
   X gap=r-l;
   X extra=X(low)*a*gap*gap*CS/(4*X(M)*N*N);
   X qa[3]={q0*CS,(q0+q1)*(CS/2)+extra,q1*CS};
   X qb[3]={z0*CS,(z0+z1)*(CS/2)+extra,z1*CS};
   // The accepted dyadic controls are propagated exactly through doubles.
   auto unpack=[](double z){
     assert(abs(z)<4 && double(Z(z*Proof::Q))/Proof::Q==z);
     return X(Z(z*Proof::Q))*S;
   };
   array<Entry,3> out;
   for(int j=0;j<3;j++)
     out[j]={ce(unpack(kk[j]),Proof::Q/CS)-qa[j],
             ce(unpack(past[j]),Proof::Q/CS)-qb[j],
             fl(unpack(debit[j]),Proof::Q/CS)};
"""
def dp(rows):
    code=exact(rows)
    code=change(code,'struct BW {','constexpr Z CS=Z(1)<<26;\nstruct BW {')
    code=change(code,'struct Entry{double c,d,l;};','struct Entry{X c,d,l;};')
    code=change(code,'-rates.surcharge(a,e,j))/double(S);','-rates.surcharge(a,e,j));')
    code=change(code,'double q0=lowerprice','X q0=lowerprice')
    a=code.index('   double extra=low/double(S)')
    b=code.index('   rec.priced=out;',a)
    code=code[:a]+PRICE+code[b:]
    a=code.index('   struct Block {int s;double')
    b=code.index('\n };\n Data prepare',a)
    code=code[:a]+Path('tools/window_strip_dp.cpp').read_text()+code[b:]
    code=change(code,'   vector<double> B(M+1);','   vector<Z> B(M+1);')
    code=change(code,'B[i]+w/double(M*S)','B[i]+w')
    code=change(code,'out.push(.5*(r+l),true);','out.push(r+l,true);')
    code=change(code,'out.push(r,r>l+1);','out.push(2*r,r>l+1);')
    code=change(code,'assert(abs(out.x[c]-n/double(N))<1e-12);','assert(out.x[c]==2*n);')
    code=change(code,'       double v=0;\n       if(e*(S/M)<=b.qs)', '       X v=0;\n       if(e*(S/M)<=b.qs)')
    code=change(code,'v+=prefixCost[i];','v+=X(prefixCost[i])*CS;')
    code=change(code,'v=s*.5*(tail.c+tail.d);','v=-Proof::I::fl(-s*(tail.c+tail.d),2);')
    a=code.index('   Z ord=Z(ceil(O.solve(lift)));')
    b=code.index('<<endl;',a)
    code=code[:a]+'''   assert(!Proof::failed && Proof::passed==BW::ktotal);
   Z ord=O.solve(lift),raw=ord;
   Z ub=rest+lift+D.solve(lift);
   cout<<n<<" "<<q0<<" "<<BW::ktotal<<" "<<ord<<" "<<goal-ub<<" "<<slack<<" "<<raw''' +code[b:]
    return '#pragma GCC optimize ("trapv")\n'+code
