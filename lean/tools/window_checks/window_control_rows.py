"""Assemble both recurrences and the weight, cap and grid proofs for each row."""
from window_checks.window_control_row import blocks,section,records,charges,candidates,fee,weights
from window_checks.window_control_full import coverage
from window_checks.window_control_weights import layout
from window_checks.window_budget import profiles
from window_work import write

def segments(rows):
    return [(g[0][0],g[0][2]-g[0][3]) for g in blocks(rows)]

def emit(pid,idx,rid,rows):
    po,kind,o=rows[0]
    pd,kind2,d=rows[1]
    assert po==pd==pid and kind=='ordinary' and kind2=='distinguished'
    w=weights(pid)
    target=999598300 if profiles()[pid][0]=='base' else 999999115
    lo,hi,*vs=charges(pid)[idx]
    assert candidates[rid][:3]==[pid,lo,hi]
    assert [len(o),len(d)]==candidates[rid][6:8]
    bound=target-w.base-w.prefix-fee(vs,candidates[rid][8])
    O,T=segments(o),segments(d)
    assert O[:len(T)]==T
    k=4000-sum(s for s,_ in T)
    n=len(T)-1
    assert 0<=k<4000
    code=lambda seq:'['+','.join(f'({a},{b})' for a,b in seq)+']'
    ns=f'Sharp.Windows.StripDP.NatControl.Row{rid:03}'
    dep=f'DiscountChecks.Join{pid:03}' if pid<4 else f'PackedChecks.Profile{pid:03}'
    budget=layout(O).replace('B000',f'B{pid:03}').replace('input000',f'input{rid:03}')
    out=f"""module
public import ProphetSecretary.Proofs.Windows.StripNatPermit
public import ProphetSecretary.Proofs.Windows.{dep}

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace {ns}
{budget}
"""
    for tag,data,total,mode in [('Ordinary',o,0,'false'),('Distinguished',d,bound,'true')]:
        txt=section(tag,data,total,True,rid,tag=='Distinguished')
        out+=txt+'\n'+coverage(tag,txt)
        out+=f"""
namespace {tag}
theorem capped : caps Strip.Saved.row{rid:03} {mode} 4000 bands = true := by decide +kernel
end {tag}
"""
    a=f'(input{rid:03}.full Strip.Saved.row{rid:03})'
    out+=f"""
def before : List (ℕ × ℕ) := {code(T)}
def after : List (ℕ × ℕ) := {code(O[len(T):])}
theorem ordinaryWeights : Weights {a} 4000 Ordinary.bands :=
  Ordinary.linked.layoutWeights Strip.Saved.row{rid:03} (layout:=partition000) rfl check000
theorem distinguishedWeights : Weights {a} 4000 Distinguished.bands :=
  Distinguished.linked.layoutWeights Strip.Saved.row{rid:03} (layout:=before) rfl
    (layoutPrefix (xs:=before) (ys:=after) check000)
theorem weightStart : {a}.earlier {k} = Integer.weight Distinguished.band{n}.l :=
  Ordinary.linked.weightAt ordinaryWeights (by decide)
    (b:=Ordinary.band{n}) (first:=Distinguished.band{n}) rfl rfl

theorem of_fees
    (ho : Fees {a} false Ordinary.bands)
    (hd : Fees {a} true Distinguished.bands)
    (hp : accumulated {a} true {k} ≤ Integer.price Distinguished.cost) :
    ∃ a : Test, Strip.Evidence Strip.Saved.row{rid:03} a := by
  have o := Ordinary.linked.controls (a:={a}) rfl rfl ordinaryWeights Ordinary.grids
    (prices_of_fees Ordinary.capped ho)
  have d := suffixControl Distinguished.linked distinguishedWeights Distinguished.grids
    Distinguished.capped hd weightStart (by decide +kernel) hp Distinguished.initial
  apply Strip.DiscountChecks.row{rid:03}
  · simpa only [Int.cast_zero,zero_div] using o
  · simpa only [StripChord.S,Int.cast_pow,Int.cast_ofNat] using d

#print axioms of_fees
end {ns}
"""
    return out
