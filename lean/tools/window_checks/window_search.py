"""Build the window recurrence for a proposed time step and charge."""
from window_work import change, run, work
from window_checks.window_time_k import time_k
from window_checks.window_price import PRICE
from window_checks.window_blocks import improved, blocks, fast


def trial(step, rounds=6, fine=0, pad=100):
    code = time_k('long long full=0,skip=0;\n'+fast(),step,fine)
    code = improved(blocks(code,[step]),rounds)
    code = change(code, 'struct Path{', PRICE+'\nstruct Path{')
    code = change(code, 'grid(k){', 'grid(k),rates(k.b,c){')
    code = change(code, ' const KGrid& grid;', ' const KGrid& grid;\n PriceBounds rates;')
    code = change(code,'int e=min(a+step,M);','int e=min((a/step+1)*step,M);')
    start = code.index('       Z L=grid.fx[first];')
    end = code.index('       X cost=',start)
    code = code[:start]+'''
       Z L=grid.fx[last];
       if(j<=FINE){
         for(int i=a;i<e;i++){
           c0=max(c0,base[i*N+j-1]-slope*(i-a));
           L=min(L,grid.fx[i*N+j-1]);
         }
       }else{
         c0+=rates.surcharge(a,e,j)+base[last]-base[first]-slope*(s-1)+ce(PAD*j,N);
         L-=PAD;
       }
       assert(L>=0);
'''.replace('FINE',str(fine)).replace('PAD',str(pad))+code[end:]
    start = code.index('   Z stdcost=path.solve(false);')
    end = code.index('\n  }', start)
    # Choose the largest uniform charge lift affordable subject to the
    # distinguished constraint, then check the ordinary constraint.
    code = code[:start]+'''
   constexpr int step=STEP;
   const Z goal=baseline?999598300:999999115;
   const Z rest=b.base+b.prefix+c.cost;
   auto total=[&](Z lift){return rest+lift+ce(path.coarse(true,step,lift),M);};
   Z lo=0,hi=3000000;
   Z raw=total(0);
   Z ov=path.coarse(false,step,0);
   if(raw<=goal && ov>0){
    while(hi-lo>10){
     Z mid=(lo+hi)/2;
     if(total(mid)<=goal)lo=mid;else hi=mid;
    }
   }
   Z lift=lo;
   Z ord=path.coarse(false,step,lift);
   if(!ord && lift){
     lo=0;hi=lift;
     while(hi-lo>10){
       Z mid=(lo+hi)/2;
       if(path.coarse(false,step,mid)<=0)hi=mid;else lo=mid;
     }
     lift=hi;
     ord=path.coarse(false,step,lift);
   }
   Z ub=total(lift);
   cout<<n<<" "<<q0<<" "<<q1<<" "<<raw<<" "<<ov<<" "<<ub<<" "<<ord<<" "<<lift<<endl;
   if(ub>goal || ord>0)ok=false;'''.replace('STEP',str(step))+code[end:]
    return code


def report(res, verbose=False):
    fail=[]
    passed=[]
    for i,rs in res.items():
        goal=999598300 if i<7 else 999999115
        for q0,q1,raw,ov,ub,ord_,lift in rs:
            ok=ord_<=0 and ub<=goal
            (passed if ok else fail).append((i,q0,lift,goal-ub,ord_))
            if verbose:
                print(i,q0,'pass' if ok else 'fail','slack',goal-ub,'ordinary',ord_,'lift',lift)
    print(len(passed),'pass',len(fail),'fail','worst slack',min((r[3] for r in passed),default=None))
    if fail:
        print('failed profiles',sorted({r[0] for r in fail}))
    return passed,fail
