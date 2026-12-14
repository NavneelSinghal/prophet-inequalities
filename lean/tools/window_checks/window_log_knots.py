"""Shared Lean log table certificates used for all 196 rows."""
from window_work import write
from window_checks.window_profile_batch import join, integers
from pathlib import Path

S=10**9
root=Path("ProphetSecretary/Proofs/Windows/LogChecks")
prefix="ProphetSecretary.Proofs.Windows.LogChecks."
ns="Sharp.Windows.Strip.LogChecks"

def loglow(i,n):
    if not i:return 0
    a=0
    while 2*i<=n:
        i*=2
        a+=693147180
    t=(n-i)*S//(n+i)
    u=t*t//S
    r=0
    for k in range(31,0,-2):
        r=S//k+r*u//S
    return a+2*(t*r//S)

def header(*mods):
    return "module\n\n"+''.join(f"public import {m}\n" for m in mods)+f"""
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace {ns}

"""

def save(name,text):
    write(root/(name+".lean"),text+f"\nend {ns}\n")

def generate():
    root.mkdir(exist_ok=True)
    src=header("ProphetSecretary.Proofs.Windows.StripKnotLog",
               "ProphetSecretary.Proofs.Windows.StripBaseBudget")
    for n in (22,4000):
        src+=f"def table{n} : ℕ → ℤ := {integers([loglow(i,n) for i in range(n+1)])}\n"
        src+=f"def ok{n} (i : ℕ) := knotLogOK {n} i (table{n} i)\n\n"
    src+="""theorem small : Span ok22 0 23 := Span.prove (by decide +kernel)

theorem charge : FeeCost.Logs table22 := by
  intro i hi
  have he := knotLog_sound (n:=22) (l:=table22 i) (i:=i) (small i (Nat.zero_le _) (Nat.lt_succ_of_le hi))
  norm_num [LogCost.x] at he ⊢
  exact he
"""
    save("Tables",src)
    proofs=[];mods=[]
    for a in range(0,4001,200):
        b=min(4001,a+200)
        mod=f"Part{a:04}"
        mods.append(prefix+mod)
        parts=[]
        src=header(prefix+"Tables")
        for i in range(a,b,20):
            name=f"knots{i:04}"
            parts.append(name)
            src+=f"theorem {name} : Span ok4000 {i} {min(i+20,b)} := Span.prove (by decide +kernel)\n"
        proofs.append(f"batch{a:04}")
        src+=f"\ntheorem {proofs[-1]} : Span ok4000 {a} {b} :=\n  {join(parts,'Span.join')}\n"
        save(mod,src)
    src=header(*mods)
    src+=f"theorem all : Span ok4000 0 4001 :=\n  {join(proofs,'Span.join')}\n"
    src+="""
theorem base : GridCost.Logs table4000 := by
  intro i hi
  have he := knotLog_sound (n:=4000) (l:=table4000 i) (i:=i) (all i (Nat.zero_le _) (Nat.lt_succ_of_le hi))
  norm_num at he ⊢
  exact he.2
"""
    save("All",src)
