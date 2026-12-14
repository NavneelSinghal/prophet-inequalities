"""Emit the corner proofs, sharing one rate module across grids and cutoffs."""
from hashlib import sha256
from pathlib import Path

from fixed_offer.direct_preflight import leaf
from fixed_offer.direct_bins import joined
from direct_cert import S, ordered_prices, rank_weights, sweep_row
from fixed_offer.direct_preflight import SAVED

MODULE = "ProphetSecretary.Proofs.Fixed"
OUT = Path("ProphetSecretary/Proofs/Fixed/DirectCorners")


BITS = 320

BASE = 1 << BITS

HIGH = BASE >> 1


def pack(xs):
    assert all(0 <= x < HIGH for x in xs)
    return sum(x << (i*BITS) for i,x in enumerate(xs))


def begin(name, imports=()):
    return ["module\n", f"public import {MODULE}.DirectPackedData",
            *(f"public import {MODULE}.{m}" for m in imports),
            f"""
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 800
set_option exponentiation.threshold 512

namespace Sharp.Fixed.Cert.DirectCorners.{name}
open Direct.PackedRank
"""]


def end(name, lines):
    lines.append(f"end Sharp.Fixed.Cert.DirectCorners.{name}\n")
    data = "\n".join(lines)
    path = OUT / (name+".lean")
    if path.exists():
        if path.read_text() != data:
            raise FileExistsError(path)
    else:
        with path.open("x") as f:
            f.write(data)
    print(path,flush=True)


def declare(name, items):
    return f"def {name} : List ℕ := [\n  "+",\n  ".join(hex(x) for x in items)+"]"


def prove(name, check):
    return f"theorem {name} : {check} = true := by decide +kernel"


def blocks(r):
    # The paper grids have at most 64 rank intervals. Split 65 samples into 33+32.
    return [(0,r+1)] if r < 33 else [(0,33),(33,r-32)]


def rate_module(l,m,r,rates):
    name = "R"+sha256(f"{l},{m},{r}".encode()).hexdigest()[:16]
    lines = begin(name,["DirectPackedChunks"])
    lines.append(f"def w : Direct.Witness := ⟨{m},{r}⟩")
    for j,(start,n) in enumerate(blocks(r)):
        rows = rates[start:start+n]
        rho = f"(Direct.PackedRank.rates {l} w {start})"
        pieces = m//5
        assert pieces*5 == m
        for b in range(pieces):
            ids = range(m-1-5*b,m-6-5*b,-1)
            stamps = ",".join(str((2*i+1)*(S//(2*m))) for i in ids)
            lines.append(f"def z{j}_{b} : List ℤ := [{stamps}]")
            for side,s in enumerate(("p","q")):
                lines.append(declare(f"{s}{j}_{b}",(pack([ws[2*i+side] for _,ws in rows])
                                                     for i in ids)))
            lines.append(prove(f"checked{j}_{b}",
                               f"weightsOK {n} {rho} z{j}_{b} p{j}_{b} q{j}_{b}"))
        for s in ("p","q","z"):
            lines.append(f"def {s}{j} := {joined(pieces,f'{s}{j}_')}")
        lines.extend([f"def e{j} : ℕ := {hex(pack([e+S for e,_ in rows]))}",
                      f"""theorem weights{j} : weightsOK {n} {rho} (stamps w.m) p{j} q{j} = true := by
  rw [show stamps w.m = z{j} by decide +kernel]
  exact {joined(pieces,f'checked{j}_','weights_append')}""",
                      prove(f"correction{j}",f"correctionOK {n} {rho} e{j}")])
    end(name,lines)
    return name


def generate(idx, tables):
    (lo,hi,x,y,n,_,m,r), (nodes,losses,_,q) = leaf(SAVED,idx)
    name = f"D{idx:03}"
    k = n.bit_length()-1
    assert n == 1<<k and S%n == 0 and 0 < r <= 64
    edges = [node[0] for node in nodes]+[S]
    assert edges == [i*(S//n) for i in range(n+1)]
    ds = [max(u,v) for u,v in zip([0]+losses,losses+[0])][::-1]
    assert len(ds) == n+1 and all(0<=d<=S for d in ds)
    rates = {l:list(rank_weights(l,m,r)) for l in (lo,hi)}
    for l in rates:
        if (l,m,r) not in tables:
            tables[l,m,r] = rate_module(l,m,r,rates[l])
    lines = begin(name,[f"DirectBins.{name}"]+
                  ["DirectCorners."+tables[l,m,r] for l in rates])
    lines.extend([f"open DirectBins.{name}", declare("ds",ds),
                  prove("debits_checked","debitOK grid grid.n ds")])
    for c,(l,a,L,A) in enumerate(((lo,x,"lo","lo"),(hi,y,"hi","hi"),
                                   (lo,y,"lo","hi"),(hi,x,"hi","lo"))):
        ref = tables[l,m,r]
        args = f"box.l.{L} box.a.{A}"
        tags = ordered_prices(l,a,m)
        ys = {i:max(0,y) for y,i in tags}
        for side,s in enumerate(("u","v")):
            lines.append(declare(f"{s}{c}",(ys[2*i+side] for i in reversed(range(m)))))
        lines.extend([prove(f"prices{c}",f"pricesOK {args} (stamps witness.m) u{c} v{c}"),
                      prove(f"shape{c}",f"shape grid {args} witness {k} stride")])
        scores = [min(v-d for v,d in zip(sweep_row(tags,w,e,edges,m),ds))+S
                  for e,w in rates[l]]
        assert all(0 <= z <= 2*S for z in scores)
        for j,(start,b) in enumerate(blocks(r)):
            t = f"t{c}_{j}"
            lines.extend([f"def {t} : ℕ := {hex(pack(scores[start:start+b]))}",
                          prove(f"scan{c}_{j}",f"scan grid witness {b} {k} stride {t} "
                                f"{ref}.e{j} ds u{c} v{c} {ref}.p{j} {ref}.q{j}"),
                          f"""theorem part{c}_{j} : Segment grid_ok {args} witness {start} {b} (lanes {t}) :=
  checkedSegment grid_ok edge shape{c} (by decide +kernel) debits_checked prices{c}
    {ref}.weights{j} {ref}.correction{j} scan{c}_{j}"""])
        f, proof = f"lanes t{c}_0", f"part{c}_0"
        if len(blocks(r)) == 2:
            f = f"join 33 ({f}) (lanes t{c}_1)"
            proof = f"({proof}.append part{c}_1)"
        lines.extend([prove(f"estimate{c}",f"finalOK grid {args} q witness ({f})"),
                      f"theorem done{c} : ready.At {args} := {proof}.corner estimate{c}"])
    lines.extend([f"""theorem covers : Direct.Covers box.l box.a :=
  DirectBins.{name}.covers done0 done1 done2 done3""",
                  f"#print axioms Sharp.Fixed.Cert.DirectCorners.{name}.covers"])
    end(name,lines)
