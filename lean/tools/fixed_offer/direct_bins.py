"""Pack direct-comparison bin coefficients and emit the corresponding Lean checks."""

from fixed_offer.direct_preflight import leaf
from fixed_offer.direct_preflight import SAVED, cap, tangent
from fixed_cert import Bin, Q, S


BITS = 144


def pack(row):
    assert all(0 <= z < 1<<BITS for z in row)
    return sum(z << (BITS*i) for i,z in enumerate(row))


def joined(count, name, op=""):
    def go(a, b):
        if b == a+1:
            return f"{name}{a}"
        k = (a+b)//2
        l, r = go(a,k), go(k,b)
        return f"({op} {l} {r})" if op else f"({l} ++ {r})"
    return go(0,count)


def emit(index):
    (l,L,a,A,n,count,m,r), (nodes,losses,tangents,q) = leaf(SAVED,index)
    assert n == len(nodes) == len(losses) and count == len(tangents) > 0
    assert n > 0 and S%n == 0
    rate, cutoff = Q(l,L), Q(a,A)
    h,g = cap(rate,cutoff)
    name = f"D{index:03}"
    parts = [f"""module

public import ProphetSecretary.Proofs.Fixed.DirectBinProof
public import ProphetSecretary.Proofs.Fixed.NodeProofs.{name}

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 800

namespace Sharp.Fixed.Cert.DirectBins.{name}
open Direct Direct.NatLoss

abbrev box := NodeProofs.{name}.box
abbrev inputs := NodeProofs.{name}.inputs
def stride : ℕ := {S//n}
def grid := NodeInputs.grid inputs stride
def witness : Witness := ⟨{m},{r}⟩
def q : ℤ := {q}
def cells := inputs.map NodeInputs.Input.word

theorem stride_pos : 0 < stride := by decide +kernel
theorem regular_ok : regular stride 0 inputs = true := by decide +kernel
theorem grid_ok : grid.ok = true := (regular_grid stride_pos regular_ok).1
theorem edge (i : ℕ) (hi : i ≤ grid.n) : grid.edge i = ↑(i*stride) :=
  (regular_grid stride_pos regular_ok).2 i hi
"""]
    per = max(1,min(12,8192//n))
    for j,start in enumerate(range(0,count,per)):
        bins, words = [], []
        for lo,hi,w in tangents[start:start+per]:
            p,wt,slope,offset,theta,err = tangent(rate,cutoff,h,g,lo,hi,w)
            packed = pack((p,wt,slope,offset+S,theta.hi,err))
            bins.append(Bin(Q(lo,hi),w).lean())
            words.append(hex(packed))
        for label,typ,items in [('bins','Bin',bins),('words','ℕ',words)]:
            parts.append(f"def {label}{j} : List {typ} := [\n  " + ",\n  ".join(items) + "]")
        parts.append(f"""theorem verified{j} : checkBins box bins{j} words{j} = true := by decide +kernel
theorem tested{j} : words{j}.all (testRow cells) = true := by decide +kernel
""")
    k = (count+per-1)//per
    parts.append(f"""def bins := {joined(k,'bins')}
def words := {joined(k,'words')}
theorem verified : checkBins box bins words = true :=
  {joined(k,'verified','checkBins_append')}
theorem tested : words.all (testRow cells) = true :=
  {joined(k,'tested','tests_append')}
theorem ready : Ready box grid bins q :=
  prepareBins NodeProofs.{name}.checks stride_pos regular_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) verified tested

def leaf : Direct.Leaf := ⟨box,grid,bins,witness,q⟩
theorem checked (h : cornersOK box grid q witness = true) : leaf.check = true :=
  ready.check (u := witness) h
theorem covers
    (h₁ : ready.At box.l.lo box.a.lo) (h₂ : ready.At box.l.hi box.a.hi)
    (h₃ : ready.At box.l.lo box.a.hi) (h₄ : ready.At box.l.hi box.a.lo) :
    Direct.Covers box.l box.a := ready.covers h₁ h₂ h₃ h₄

#print axioms covers
#print axioms checked
end Sharp.Fixed.Cert.DirectBins.{name}
""")
    return "\n".join(parts)
