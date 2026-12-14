"""Emit the three dyadic columns that certify the mesh shared by all strips in a profile."""
from window_work import nat_vector

S, Q = 10**9, 1 << 50


def mesh_columns(L, D):
    assert len(L) == len(D) == 4001
    R = [(Q*S+x-1)//x for x in L]
    H = [(Q*x+4000*S-1)//(4000*S) for x in D]
    lower = [Q*x//S for x in L]
    assert all(0 <= v <= 1 << 52 for col in (R,H,lower) for v in col)
    return R, H, lower


def mesh_source(L, D, name="mesh"):
    def word(v):
        return nat_vector(v,72).split("Nat.shiftRight ",1)[1].split(" (Nat.mul i",1)[0]
    values = ",\n   ".join(map(word,mesh_columns(L,D)))
    return f"def {name} : MeshWords :=\n  ⟨{values}⟩\n"


def check_strip(cols, z):
    i,j = z[4:6]
    r0,r1,h0,h1 = z[7:11]
    ll,dl = z[14:16]
    assert 0 <= i < j <= 4000 and j-i <= 256 and 0 <= dl <= ll
    for data,(x,y),upper in zip(cols,((r0,r1),(h0,h1),(ll,ll-dl)),(True,True,False),strict=True):
        assert min(x,y) >= 0 and max(x,y) <= 1 << 52
        for k in range(i,j+1):
            delta = x*(j-k) + y*(k-i) - data[k]*(j-i)
            assert (delta if upper else -delta) >= 0, (i,j,k,x,y,delta)


def profile(pid, block=64):
    """Emit the shared proof for pid, referencing the first row's QuoteChecks."""
    import re
    from window_checks.window_quote import ROOT, ROWS, tables
    from window_checks.window_profile_batch import join

    ids = [r for r,c in enumerate(ROWS) if c == pid]
    if not ids or block < 1:
        raise ValueError("unknown profile or invalid block length")
    first = ids[0]
    text = (ROOT/f"ProfileChecks/P{pid:03}.lean").read_text()
    m = re.search(r'def left : ℕ → ℤ := fun i => Int.ofNat \(packed (\d+) #\[(.*?)\] i\)',text,re.S)
    bits = int(m[1])
    chunks = list(map(int,m[2].split(',')))
    L = [(chunks[i//64]>>(i%64*bits)) % (1<<bits) for i in range(4001)]
    dep = f"BudgetChecks.B{pid:03}" if pid < 4 else f"PackedChecks.Profile{pid:03}"
    ns = f"Sharp.Windows.StripDP.Poly.MeshChecks.M{pid:03}"
    src = [f"""module
public import ProphetSecretary.Proofs.Windows.StripKernelMesh
public import ProphetSecretary.Proofs.Windows.{dep}
public import ProphetSecretary.Proofs.Windows.QuoteChecks.Q{first:03}

@[expose] public section
noncomputable section
namespace {ns}
open Sharp.Windows.Strip
open BudgetChecks.B{pid:03} QuoteChecks.Q{first:03}
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

{mesh_source(L,tables(first).D)}
def item := mesh.node input{first:03} areas.D
"""]
    names = []
    for i in range(0,4001,block):
        name = f"nodes{i:04}"
        names.append(name)
        src.append(f"theorem {name} : Span item {i} {min(i+block,4001)} := Span.prove (by decide +kernel)")
    src.append(f"""
theorem checked : Span item 0 4001 :=
  {join(names,'Span.join')}

theorem valid{first:03} : mesh.Valid (input{first:03}.full Saved.row{first:03}) :=
  MeshWords.valid (p:=input{first:03}) (D:=areas.D) Saved.row{first:03}
    areas_valid.D_eq (fun i hi => checked i (Nat.zero_le i) (Nat.lt_succ_of_le hi))""")
    for rid in ids[1:]:
        src.append(f"""
theorem valid{rid:03} : mesh.Valid (input{rid:03}.full Saved.row{rid:03}) :=
  MeshWords.reuse (p:=input{first:03}) Saved.row{rid:03} rfl valid{first:03}""")
    return "\n".join(src)+f"\n\nend {ns}\n"
