   // Amounts use A units per scaled price. B is unscaled. F absorbs
   // the factor 1/(M*S). Probability half-grid coordinates use N2.
   struct Block {int s;Z ba,be,bm;X fixed;int cap;};
   struct Coeff {X c,d,l;};
   vector<Block> block;
   vector<Coeff> coeff;
   vector<int> x{0},right{0};
   static constexpr X N2=2*N,U=X(1)<<43,unit=N2*U;
   void push(int u,bool check){x.push_back(u);right.push_back(check);}
   static X floorq(X x,X y){assert(y>0);return x/y-(x%y<0);}
   static X ceilq(X x,X y){return -floorq(-x,y);}
   Z solve(Z lift)const{
     vector<X>A(x.size()),F(x.size());
     int idx=0;
     for(auto &b:block){
       X ba=b.ba,bm=b.bm,be=b.be,s=b.s;
       if(b.cap<0){A.back()+=(unit/CS)*b.fixed-unit*b.s*lift;continue;}
       assert(0<=ba && ba<=bm && bm<=be);
       X Aa=0,Ha=0,Am=0,Hm=0;
       for(int j=1;j<=b.cap;j++){
         const auto &q=coeff[idx++];
         X r=N2-x[j],dx=x[j]-x[j-1];
         X first=(unit/CS)*q.c-U*x[j]*lift;
         X last=(unit/CS)*q.d-U*x[j]*lift;
         X debit=r>0?floorq((unit/CS)*q.l*s,r*M*S):0;
         X Ab=A[j],Fb=F[j];
         X leftA=Aa-dx*Ha,leftD=Aa-Ha*(r+dx);
         X leftMidA=Am-dx*Hm,leftMidD=Am-Hm*(r+dx);
         X cost=s*(first+last)/2;
         X top=max(Ab+cost,leftA),curv=0;
         if(s>1){
           curv=ceilq(s*s*(last-first),2*(s-1));
           X need=leftMidA-Ab-curv;
           top=max(top,ceilq(s*(Ab+cost)+2*(s-1)*need,3*s-2));
           curv+=max(X(0),need-top);
           cost=s*first+ceilq((s-1)*curv,s);
           top=max(top,Ab+cost);
         }
         assert(s*(cost-s*first)>=(s-1)*curv && s*(cost-s*last)>=-(s-1)*curv);
         auto upper=[&](X v){
           if(!r)return X(0);
           X y=Fb+debit+(bm?floorq(v-Ab-cost,r*bm):0);
           if(ba)y=min(y,floorq(v-leftD,r*ba));
           if(s>1 && be)y=min(y,floorq(v+Ab+curv-leftMidD-r*ba*Fb,r*be));
           return y;
         };
         // Increase the amount only if the right-hand slope constraints
         // need it. upper(v) is nondecreasing. Exact inequalities below
         // suffice regardless of which amount was chosen.
         auto shortfall=[&](X v){
           X f=upper(v),d=X(0);
           if(!r || !ba)d=max(d,leftD-v);
           if(s>1 && (!r || !be))d=max(d,leftMidD-v-Ab-curv);
           if(right[j]){
             d=max(d,Aa-v-dx*ba*f);
             if(s>1)d=max(d,Am-v-Ab-curv-dx*(ba*Fb+be*f));
           }
           return d;
         };
         X need=shortfall(top);
         if(need>0){
           X lo=top,hi=top+need;
           while(hi-lo>1){
             X mid=lo+(hi-lo)/2;
             if(shortfall(mid)>0)lo=mid;else hi=mid;
           }
           top=hi;
         }
         X f=upper(top);
         assert(top>=Ab+cost && top>=Ab+cost+r*bm*(f-Fb-debit));
         assert(top>=leftA && top-r*ba*f>=leftD);
         assert(!right[j] || top+dx*ba*f>=Aa);
         assert(s==1 || (top+Ab+curv>=leftMidA &&
           top+Ab+curv-r*(ba*Fb+be*f)>=leftMidD));
         assert(s==1 || !right[j] || top+Ab+curv+dx*(ba*Fb+be*f)>=Am);
         Aa=top; Ha=ba*f;
         Am=top+Ab+curv; Hm=ba*Fb+be*f;
         A[j]=top;F[j]=f;
       }
       for(int j=b.cap+1;j<int(x.size());j++){
         A[j]=Aa-Ha*(x[j]-x[b.cap]); F[j]=F[b.cap];
       }
     }
     assert(idx==int(coeff.size()));
     X result=ceilq(A.back(),unit*M);
     assert(result>-(X(1)<<60)&&result<(X(1)<<60));
     return Z(result);
   }
