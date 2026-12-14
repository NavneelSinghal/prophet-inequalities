"""Lean receipts for the distinguished prefix and the zero-discount case.

Each of the three sums is computed with rational summands from the
original integer nodes. Only the stored summands are rounded.
"""
from pathlib import Path
from itertools import accumulate
from window_checks.window_weights import weights, fine, profiles, charges, S, M, up
from window_checks.window_profile_batch import join, integers
from window_work import write

root = Path("ProphetSecretary/Proofs/Windows/PrefixChecks")

def bracket(i):
    w=weights(i)
    p=w.PR
    d=w.D
    a,b=w.prefix_bracket
    star=profiles()[i][1]
    L=fine(i).L
    assert star and 0<a<=b<=M and p[a]<8000*S
    def mid(j,k):
        v=32000*S-4*(p[j]-p[k])+3*L[k]+L[k+1]
        assert v>0
        return v
    def trap(k):
        x=8000*S-p[a]+p[k]
        y=8000*S-p[a]+p[k+1]
        return up(4000*S*S*(x+y),x*y)
    A=[trap(k) for k in range(a)]
    B=[32000*S*S//mid(b,k) for k in range(b)]
    C=[4*S*(2*d[b]-2*d[k]-w.W[k])//mid(a,k) for k in range(a)]
    assert sum(A)<=star*M<=sum(B)
    assert star*d[b]-sum(C)*S<=w.prefix*M*S
    return a,b,A,B,C

def generate(i):
    first=sum(int(x[3][1]) for x in profiles()[:i])
    w=weights(i)
    star=profiles()[i][1]
    src=[f"""module

public import ProphetSecretary.Proofs.Windows.Strip{"ReceiptReuse" if i>=2 and star else "PrefixCheck"}
public import ProphetSecretary.Proofs.Windows.StripZero
public import ProphetSecretary.Proofs.Windows.BudgetChecks.B{i:03}

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace Sharp.Windows.Strip.PrefixChecks.R{i:03}
open MeshChecks.M{i:03} BudgetChecks.B{i:03} StripChord GridCost
"""]
    if star:
        a,b,A,B,C=bracket(i)
        src.append(f"""def v : GridCost.Bracket :=
  ⟨{a},{b},{integers(A)},{integers(B)},{integers(C)}⟩""")
        if i>=2:
            sums=[w.D[:b+1],w.PR[:b+1]]+[[0,*accumulate(f)] for f in (A,B,C)]
            src.append("def s : PrefixReceipt := ⟨"+",".join(map(integers,sums))+"⟩")
            src.append(f"theorem ok : s.ok input{first:03} v {w.prefix} = true := by decide +kernel")
            tests=[(f"s.{name} input{first:03} v",n) for name,n in zip(
                ["trapInt","rectInt","lossInt","step"],[a,b,a,b])]
        else:
            src.append(f"\ntheorem ok : v.ok input{first:03} {w.prefix} = true := by decide +kernel")
            tests=[(f"upperItem (trap input{first:03} v.i) v.a",a),
                   (f"lowerItem (rect input{first:03} v.j) v.b",b),
                   (f"lowerItem (loss input{first:03} v.i v.j) v.c",a)]
        for idx,(test,n) in enumerate(tests):
            src.append(f"def test{idx} := {test}")
            parts=[]
            for j in range(0,n,100):
                name=f'part{idx}_{j}'
                src.append(f"theorem {name} : Span test{idx} {j} {min(n,j+100)} := Span.prove (by decide +kernel)")
                parts.append(name)
            src.append(f"theorem sum{idx} : Span test{idx} 0 {n} :=\n  {join(parts,'Span.join')}")
    else:
        src.append(f"""theorem ratios : Span (fun k => decide (input{first:03}.ratio k = 0)) 0 4000 :=
  Span.prove (by decide +kernel)""")
    for k in range(first,first+len(charges(i))):
        n=f'input{k:03}'
        a=f'({n}.full Saved.row{k:03})'
        src.append(f"\ntheorem bound{k:03} : PrefixTest {a} ((({w.prefix}:ℤ):ℝ)/S) :=")
        if star:
            if i>=2:
                src.append(f"  prefix_integer_reuse (p:=input{first:03}) (v:=v) (s:=s) valid{k:03} rfl ok sum0 sum1 sum2 sum3")
            else:
                src.append(f"  prefix_bound (v:=v) valid{k:03} ok sum0 sum1 sum2")
        else:
            src.append(f"""  Or.inl ⟨by change ((0:ℕ):ℝ)/4000 = 0; simp, by simp⟩

theorem discount{k:03} : Discount {a} := by
  apply DiscountGrid.zero valid{k:03} ({n}.full_shape Saved.row{k:03}).ratio
  · change ((0:ℕ):ℝ)/4000 = 0
    simp
  intro i hi
  have he : {n}.ratio i = 0 := of_decide_eq_true (ratios i (Nat.zero_le _) hi)
  simp [scaled,he]""")
    src.append(f"\nend Sharp.Windows.Strip.PrefixChecks.R{i:03}\n")
    return '\n'.join(src)
