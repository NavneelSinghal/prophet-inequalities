"""Generate the Lean base and charge calculations for each window profile.

Use after window_profile_batch.py, window_mesh.py and window_log_knots.py.
The allowed distinguished bound is chosen by subtracting the three costs
from the desired total. A separate proof must check the two recurrences.
"""
from pathlib import Path
from fractions import Fraction as F
from window_checks.window_weights import weights, fine, charges, profiles, S, M, K, up
from window_checks.window_log_knots import loglow
from window_checks.window_profile_batch import join, integers
from window_work import write

root = Path("ProphetSecretary/Proofs/Windows/BudgetChecks")
candidates = [list(map(int,l.split())) for l in
              Path('inputs/secretary/windows/strip-candidates.txt').read_text().splitlines()]

def base_cells(i):
    f,w=fine(i),weights(i)
    g=720000000 if profiles()[i][0]=="base" else 722635390
    def cost(j):
        x=j*(S//M)
        return S-x-x*loglow(j,M)//S+up(S*S,f.U[j])-S*S//g
    c=list(map(cost,range(M+1)))
    cells=[]
    for j in range(M):
        us=f.U[j]+f.U[j+1]
        ls=f.L[j]+f.L[j+1]
        cells.append(us+up(w.W[j]*(c[j]+c[j+1]),S)-w.ratio[j]*(us-ls)//S)
    assert up(sum(cells),2*M)==w.base
    return cells

def fee(v,lift):
    # The sign of each coefficient selects both endpoints of the
    # primitive interval. The only rounding here is the final ceiling.
    def term(j,coeff,second):
        def primitive(i,upper):
            l=loglow(i,K)+(120 if upper else 0)
            x=F(i,K)
            if second:return (1+2*F(l,S))*x*x/4
            return (1+F(l,S))*x
        return coeff*(primitive(j+1,coeff>=0)-primitive(j,coeff<0))
    total=F()
    for j in range(K):
        d=v[j+1]-v[j]
        total+=term(j,v[j]+lift-j*d,False)+term(j,K*d,True)
    return up(total.numerator,total.denominator)

def block_weights(i,lo,hi,step):
    _,star,_,_=profiles()[i]
    omega=weights(i).omega
    cuts={0,M,lo//(S//M),up(hi,S//M),star//(S//M)}
    cuts=sorted(cuts | set(range(0,M,step)))
    pieces=[]
    for a,b in zip(cuts,cuts[1:]):
        pieces.extend([min(omega[a:b])]*(b-a))
    assert len(pieces)==M and all(0<=x<=y for x,y in zip(pieces,omega))
    return pieces

def generate(i):
    label,star,rate,_=profiles()[i]
    suff="base" if label=="base" else "sharp"
    first=sum(int(x[3][1]) for x in profiles()[:i])
    w=weights(i)
    goal=999598300 if label=="base" else 999999115
    p=f"ProfileChecks.P{i:03}"
    src=[f"""module

public import ProphetSecretary.Proofs.Windows.StripBlockWeight
public import ProphetSecretary.Proofs.Windows.MeshChecks.M{i:03}
public import ProphetSecretary.Proofs.Windows.LogChecks.Tables
import Mathlib.Tactic.NormNum

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace Sharp.Windows.Strip.BudgetChecks.B{i:03}
open MeshChecks.M{i:03} LogChecks StripChord

def values : ℕ → ℤ := {integers(base_cells(i))}
def test := GridCost.cellOK row{first:03} Saved.row{first:03} table4000 values

theorem subtotal : GridCost.subtotal values 4000 ≤ ({w.base}:ℤ)*8000 := by decide +kernel
"""]
    parts=[]
    for j in range(0,M,100):
        name=f"block{j:04}"
        parts.append(name)
        src.append(f"theorem {name} : Span test {j} {j+100} := Span.prove (by decide +kernel)")
    src.append(f"theorem ready : Span test 0 4000 :=\n  {join(parts,'Span.join')}")
    for k,(lo,hi,*v) in enumerate(charges(i),first):
        candidate=candidates[k]
        assert candidate[:3]==[i,lo,hi]
        lift=candidate[8]
        f=fee(v,lift)
        d=goal-w.base-w.prefix-f
        row=f"row{k:03}"
        block=block_weights(i,lo,hi,candidate[3])
        n=f"input{k:03}"
        a=f"({n}.full Saved.{row})"
        src.append(f"""
def weights{k:03} : ℕ → ℤ := {integers(block)}
def {n} := ({row}.shift ({lift})).replaceOmega weights{k:03}
theorem weightsOK{k:03} : BlockWeight ({row}.shift ({lift})) Saved.{row} weights{k:03} :=
  ⟨mesh{k:03}.shift ({lift}),Span.prove (by decide +kernel)⟩

theorem valid{k:03} : {a}.valid :=
  weightsOK{k:03}.valid

theorem fee{k:03} : FeeCost.check {n} table22 ({f}) = true := by decide +kernel

theorem finish{k:03} (hv : Exact.Covers Exact.Input.g{suff} Exact.Input.v{suff}6)
    (hl : GridCost.Logs table4000)
    (hχ : Discount {a}) (ht : PrefixTest {a} ((({w.prefix}:ℤ):ℝ)/S))
    (ho : Controls {a} false 0) (hd : Controls {a} true ((({d}:ℤ):ℝ)/S)) :
    ∃ a : Test, Evidence Saved.{row} a := by
  have hc : RowCosts {n} Saved.{row} :=
    rowCosts (p:={n}) (r:=Saved.{row}) (b:={w.base}) (t:={w.prefix}) (d:=({d})) ready subtotal hl charge
      fee{k:03} (by decide +kernel) ht ho hd
  exact weightsOK{k:03}.done (active := {str(bool(star)).lower()}) (lambda := {rate})
    (by change (Exact.Input.g{suff}:ℝ) = reward {str(label=="base").lower()}; norm_num [Exact.Input.g{suff},reward])
    hv {p}.checked (by decide +kernel) (fun _ => rfl) hχ hc""")
    src.append(f"\nend Sharp.Windows.Strip.BudgetChecks.B{i:03}\n")
    return '\n'.join(src)
