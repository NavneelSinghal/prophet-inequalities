"""Lean discount tables and conditional row theorems.

The row proof takes two recurrence bounds. All other inputs are the
checked cost, profile, polygon, prefix and logarithm tables.
"""
from pathlib import Path
from itertools import accumulate
from window_checks.window_discount import discount, fine
from window_checks.window_weights import weights, profiles, charges
from window_checks.window_profile_batch import join, integers
from window_checks.window_budget import candidates, fee
from window_work import write

root = Path("ProphetSecretary/Proofs/Windows/DiscountChecks")

def batch(src,name,f,n,size=100):
    src.append(f"def {name}Test := {f}")
    parts=[]
    for j in range(0,n,size):
        ident=f"{name}_{j:04}"
        parts.append(ident)
        src.append(f"theorem {ident} : Span {name}Test {j} {min(n,j+size)} := Span.prove (by decide +kernel)")
    src.append(f"theorem {name} : Span {name}Test 0 {n} :=\n  {join(parts,'Span.join')}\n")

def generate(i):
    first=sum(int(x[3][1]) for x in profiles()[:i])
    w=weights(i)
    base=profiles()[i][0]=="base"
    active=bool(profiles()[i][1])
    suff="base" if base else "sharp"
    goal=999598300 if base else 999999115
    src=[f"""module

public import ProphetSecretary.Proofs.Windows.Strip{"ReceiptReuse" if i>=2 and active else "DiscountPass"}
public import ProphetSecretary.Proofs.Windows.BudgetChecks.B{i:03}

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace Sharp.Windows.Strip.DiscountChecks.D{i:03}
open BudgetChecks.B{i:03} GridCost
"""]
    if active:
        a,b=w.chi
        old,f,c,D,x,y,z=discount(i)
        src.append(f"""def table : DiscountTable :=
  ⟨{a},{b},{integers(f)},{integers(old)},{c},{D},{integers(x)},{integers(y)},{integers(z)}⟩""")
        if i>=2:
            U=fine(i).U
            def prefix(seq):
                return list(accumulate(seq, initial=0))
            height=prefix(old[:a])
            arrays=[w.PR[:b+1],prefix(u+v for u,v in zip(U[:b],U[1:])),height,
                    prefix(f),prefix(v*(height[k]+height[k+1]) for k,v in enumerate(f)),
                    prefix(x),prefix(y),prefix(z)]
            src.append("def s : DiscountReceipt := ⟨"+",".join(map(integers,arrays))+"⟩")
            src.append(f"theorem ok : s.header table input{first:03} = true := by decide +kernel\n")
            for name,test,n in [("upper","upperItem",a),("lower","lowerItem",b),
                     ("mass","massItem",b),("rescale","weightItem",a),
                     ("points","pointOK",4000),("steps","step",b)]:
                batch(src,name,f"s.{test} table input{first:03}",n)
            src.append(f"""theorem tested : s.Bounds table input{first:03} :=
  ⟨ok,upper,lower,mass,rescale,points,steps⟩""")
            for k in range(first,first+len(charges(i))):
                src.append(f"""
theorem discount{k:03} : Discount (input{k:03}.full Saved.row{k:03}) :=
  DiscountReceipt.reuse (s:=s) (d:=table) (p:=input{first:03}) valid{k:03} rfl tested""")
            src.append(f"\nend Sharp.Windows.Strip.DiscountChecks.D{i:03}\n")
            return '\n'.join(src)
        src.append(f"\ntheorem ok : table.header input{first:03} = true := by decide +kernel\n")
        for name,f,n in [
            ("upper",f"upperItem (table.leftTerm input{first:03}) table.upper",a),
            ("lower",f"lowerItem (table.rightTerm input{first:03}) table.lower",b),
            ("mass",f"upperItem (table.massTerm input{first:03}) table.mass",b),
            ("rescale",f"table.weightItem input{first:03}",a),
            ("points",f"table.pointOK input{first:03}",4000)]:
            batch(src,name,f,n)
        src.append(f"""theorem tested : table.Bounds input{first:03} :=
  ⟨ok,upper,lower,mass,rescale⟩""")
        for k in range(first,first+len(charges(i))):
            src.append(f"""
theorem discount{k:03} : Discount (input{k:03}.full Saved.row{k:03}) :=
  DiscountTable.verified (d:=table) (p:=input{k:03}) tested points valid{k:03}""")
    src.append(f"\nend Sharp.Windows.Strip.DiscountChecks.D{i:03}\n")
    return '\n'.join(src)

def complete(i):
    first=sum(int(x[3][1]) for x in profiles()[:i])
    w=weights(i)
    base=profiles()[i][0]=="base"
    suff="base" if base else "sharp"
    goal=999598300 if base else 999999115
    src=[f"""module

public import ProphetSecretary.Proofs.Windows.DiscountChecks.D{i:03}
public import ProphetSecretary.Proofs.Windows.PrefixChecks.R{i:03}
public import ProphetSecretary.Proofs.Windows.PolygonChecks.All{suff}
public import ProphetSecretary.Proofs.Windows.LogChecks.All

@[expose] public section
namespace Sharp.Windows.Strip.DiscountChecks
open BudgetChecks.B{i:03} D{i:03} PrefixChecks.R{i:03} StripChord
"""]
    for k,(_,_,*v) in enumerate(charges(i),first):
        amount=goal-w.base-w.prefix-fee(v,candidates[k][8])
        a=f"(input{k:03}.full Saved.row{k:03})"
        src.append(f"""theorem row{k:03} (ho : Controls {a} false 0)
    (hd : Controls {a} true ((({amount}:ℤ):ℝ)/S)) :
    ∃ a : Test, Evidence Saved.row{k:03} a :=
  finish{k:03} Exact.Input.bound{suff}6 LogChecks.base discount{k:03} bound{k:03} ho hd
""")
    src.append("end Sharp.Windows.Strip.DiscountChecks\n")
    return '\n'.join(src)
