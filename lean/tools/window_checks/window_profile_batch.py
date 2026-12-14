"""Emit Lean witnesses for one or more window profile envelopes.

The starting vertices are the six-round tables in PolygonChecks. Each
profile records its decision path, the coarse and fine upper bounds, and
the reason for each of the 4,000 lower bounds in the reverse sweep.
"""
from pathlib import Path
from window_checks.window_fine import fine,coarse,profiles
from window_work import write

root = Path("ProphetSecretary/Proofs/Windows/ProfileChecks")

def vector(values, bits=None):
    if bits is None:
        bits=max(abs(x).bit_length() for x in values)
    assert all(0<=x<1<<bits for x in values)
    pieces=[sum(x<<(bits*j) for j,x in enumerate(values[i:i+64]))
            for i in range(0,len(values),64)]
    return f'packed {bits} #[\n    '+',\n    '.join(map(str,pieces))+']'

def integers(values):
    return 'fun i => Int.ofNat ('+vector(values)+' i)'

def witness(row):
    if row==("inherited",):return 0
    kind,a,b=row
    assert kind in ("clash","area") and max(a,b)<128
    return (16384 if kind=="clash" else 32768)+128*a+b

def join(names,op):
    if len(names)==1:return names[0]
    h=len(names)//2
    return f'({op} {join(names[:h],op)} {join(names[h:],op)})'

def generate(i, block=250):
    label,star,rate,rows=profiles()[i]
    suffix="base" if label=="base" else "sharp"
    first=sum(int(data[3][1]) for data in profiles()[:i])
    row=f'Saved.row{first:03}'
    lo,hi,pairs=coarse(i)
    mesh=fine(i)
    active=str(bool(star)).lower()
    v=f'Exact.Input.v{suffix}6'
    g=f'Exact.Input.g{suffix}'
    src=[f"""module

public import ProphetSecretary.Proofs.Windows.StripProfileBatch
public import ProphetSecretary.Proofs.Windows.PolygonChecks.Table{suffix}

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace Sharp.Windows.Strip.ProfileChecks.P{i:03}
open StripChord

def endsAt := {vector([a*128+b for a,b in pairs])}

def lower : ℕ → ℤ := {integers(lo)}
def upper : ℕ → ℤ := {integers(hi)}
def cum : ℕ → ℤ := {integers(mesh.cum)}
def left : ℕ → ℤ := {integers(mesh.L)}
def right : ℕ → ℤ := {integers(mesh.U)}
def reason := {vector([witness(w) for w in mesh.witnesses])}

def data : Tables := ⟨lower,upper,fun i => (endsAt i / 128,endsAt i % 128),cum,
    fun j => if {active} then Early.early (gInt {row}.base) {rate} j else 0,
    left,right,fun j => decodeWitness (reason j)⟩

theorem header : data.header {g} {v} {row}.path = true := by decide +kernel
"""]
    all_proofs=[]
    for field,n in (("fineItem",4001),("sweepItem",4000)):
        proofs=[]
        for start in range(0,n,block):
            name=f'{field}{start:04}'
            end=min(start+block,n)
            src.append(f'theorem {name} : Span data.{field} {start} {end} := Span.prove (by decide +kernel)')
            proofs.append(name)
        all_proofs.append(join(proofs,'Span.join'))
    src.append(f"""
theorem checked : data.check {g} {v} {row}.path = true :=
  Tables.of_batches header
    {all_proofs[0]}
    {all_proofs[1]}

end Sharp.Windows.Strip.ProfileChecks.P{i:03}
""")
    return '\n'.join(src)
