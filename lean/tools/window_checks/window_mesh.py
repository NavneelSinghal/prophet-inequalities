"""Generate the profile mesh and the inequalities at the grid points."""
from pathlib import Path
from window_checks.window_weights import weights,charges,profiles
from window_checks.window_profile_batch import integers,join
from window_work import write

root = Path("ProphetSecretary/Proofs/Windows/MeshChecks")

def batch(src,name,check):
    parts=[]
    for k in range(0,4000,250):
        part=f"{name}{k:04}"
        parts.append(part)
        src.append(f"theorem {part} : Span ({check}) {k} {k+250} := Span.prove (by decide +kernel)")
    src.append(f"theorem {name} : Span ({check}) 0 4000 :=\n  {join(parts,'Span.join')}\n")

def generate(i):
    label,star,rate,_=profiles()[i]
    assert star % 250000 == 0
    suff="base" if label=="base" else "sharp"
    first=sum(int(x[3][1]) for x in profiles()[:i])
    w=weights(i)
    p=f"ProfileChecks.P{i:03}"
    src=[f"""module

public import ProphetSecretary.Proofs.Windows.StripRow
public import ProphetSecretary.Proofs.Windows.ProfileChecks.P{i:03}
import Mathlib.Tactic.NormNum

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace Sharp.Windows.Strip.MeshChecks.M{i:03}

def W : ℕ → ℤ := {integers(w.W)}
def chi : ℕ → ℤ := {integers(w.ratio)}
def omega : ℕ → ℤ := {integers(w.omega)}
"""]
    inputs=charges(i)
    for k,(_,_,*v) in enumerate(inputs,first):
        vec=','.join(map(str,v))
        src.append(f"""def row{k:03} : Input :=
  ⟨{p}.data,{star//250000},W,chi,omega,fun j => (#[{vec}] : Array ℤ)[j]?.getD 0⟩""")
    batch(src,"cells",f"row{first:03}.item")
    batch(src,"moving",f"row{first:03}.omegaItem Saved.row{first:03}")
    src.append(f"""theorem nodes : row{first:03}.nodesOK Saved.row{first:03} = true := by decide +kernel""")
    for k in range(first,first+len(inputs)):
        row=f"row{k:03}"
        active=str(bool(star)).lower()
        src.append(f"""
theorem mesh{k:03} : MeshProof {row} Saved.{row} :=
  ⟨by decide +kernel,nodes,cells,moving,by decide +kernel⟩

theorem done{k:03} (hv : Exact.Covers Exact.Input.g{suff} Exact.Input.v{suff}6)
    (hd : Discount ({row}.full Saved.{row})) (hc : RowCosts {row} Saved.{row}) :
    ∃ a : Test, Evidence Saved.{row} a :=
  mesh{k:03}.done (active := {active}) (lambda := {rate})
    (by change (Exact.Input.g{suff}:ℝ) = reward {str(label=="base").lower()}; norm_num [Exact.Input.g{suff},reward])
    hv {p}.checked (by decide +kernel) (fun _ => rfl) hd hc""")
    src.append(f"\nend Sharp.Windows.Strip.MeshChecks.M{i:03}\n")
    return '\n'.join(src)
