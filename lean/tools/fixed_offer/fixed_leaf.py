"""Write the modules that verify the raised-stream bounds."""
from fixed_cert import Tree
from fixed_offer.fixed_chunks import (GENERATED, parse_leaf, node_costs, boundary_credits,
                          prepared_values, lean_list)
from fixed_offer.fixed_fast_bins import row, params, tuple_lean

DEST=GENERATED.parent/"RaisedChunks"
LEAVES=tuple(f"RaisedL{i}" for i in range(78))

def balanced(op,parts):
    if len(parts)==1:
        return parts[0]
    middle=len(parts)//2
    return f"({op} {balanced(op,parts[:middle])} {balanced(op,parts[middle:])})"

def generate(i,size=16):
    key=f"L{i}"
    source=GENERATED/f"Raised{key}.lean"
    leaf=parse_leaf(source)
    cuts=[*range(0,len(leaf.nodes),size),len(leaf.nodes)]
    costs=node_costs(leaf)
    endpoints=[boundary_credits(leaf,costs,b,cuts) for b in leaf.bins]
    credit=lambda j,k:endpoints[j][k]
    nb=len(leaf.bins)
    out=[f"""module

public import ProphetSecretary.Proofs.Fixed.CertFastBins

@[expose] public section
open Sharp.Fixed.Cert
namespace RaisedWitness
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Parts{key}
def d : Box := {leaf.box()}
def root : Root := {tuple_lean(leaf.root)}"""]
    for j,b in enumerate(leaf.bins):
        out.extend([f"def b{j} : Bin := {b.lean()}",
            f"def p{j} : Fast.Params := {tuple_lean(params(leaf,b))}",
            f"theorem tangent{j} : (b{j}.ok d && tangentOK d b{j}) = true := by decide +kernel",
            f"theorem pars{j} : Fast.paramsOK d b{j} p{j} = true := Fast.params (by decide +kernel)"])
    out.append(f"def bs : List Bin := [{','.join(f'b{j}' for j in range(nb))}]")
    out.append("theorem headerOK : header d root bs = true := by decide +kernel")
    for k,end in zip(cuts,cuts[1:]):
        ns=leaf.nodes[k:end]
        vals=prepared_values(leaf,costs,k,end)
        out.extend([f"def ns{k} : List Node := {lean_list(n.lean() for n in ns)}",
            f"def vs{k} : List Values := {lean_list(tuple_lean(t.lean() for t in v) for v in vals)}",
            f"def us{k} : List Fast.Row := {lean_list(tuple_lean(row(leaf,n,v)) for n,v in zip(ns,vals,strict=True))}",
            f"theorem nodes{k} : ns{k}.all (nodeOK d) = true := Fast.nodes (by decide +kernel)",
            f"theorem vals{k} : prepared d ns{k} vs{k} = true := Fast.values (by decide +kernel)",
            f"theorem rows{k} : Fast.rowsOK d ns{k} vs{k} us{k} = true := by decide +kernel"])
        for j in range(nb):
            xy=f"{ns[0].x} {credit(j,k)} {ns[-1].y} {credit(j,end)}"
            out.append(f"""theorem run{j}_{k} : chunk d b{j} ns{k} {xy} = true :=
  of_prepared vals{k} (Fast.checked pars{j} rows{k} (by decide +kernel))""")
    ids=cuts[:-1]
    out.append("def ns : List Node := "+balanced("List.append",[f"ns{k}" for k in ids]))
    out.append("theorem valid : ns.all (nodeOK d) = true :=\n  "+
               balanced("join_nodes",[f"nodes{k}" for k in ids]))
    bins="nil_bins"
    for j in reversed(range(nb)):
        out.append(f"theorem sweep{j} : chunk d b{j} ns 0 {credit(j,0)} Sharp.IID.Middle.Q.scale 0 = true :=\n  "+
                   balanced("join_chunk",[f"run{j}_{k}" for k in ids]))
        bins=f"(cons_bin tangent{j} sweep{j}\n    {bins})"
    tail=source.read_text().split(f"def t{key} :",1)[1]
    out.append(f"""theorem bins : binsOK d ns bs = true :=
  {bins}
end Parts{key}

open Parts{key} in
def data{key} : Leaf := ⟨d,root,ns,bs⟩
open Parts{key} in
theorem pass{key} : data{key}.check = true := finish_leaf headerOK valid bins
def t{key} :{tail}""")
    return "\n".join(out)

def generate_join(source=None):
    """Return the rewritten join in memory, even before all leaves exist."""
    if source is None:
        source=(GENERATED/"RaisedJoin.lean").read_text()

    def header(folder):
        return Tree.header(".".join((*folder.parts,name)) for name in LEAVES)

    old=header(GENERATED)
    if not source.startswith(old) or any("import" in line.split()
                                         for line in source[len(old):].splitlines()):
        raise ValueError("RaisedJoin must import CertAssembly and exactly RaisedL0 through RaisedL77")
    return header(DEST)+source[len(old):]

def write_once(dst,text):
    DEST.mkdir(exist_ok=True)
    if dst.exists():
        if dst.read_bytes()!=text.encode():
            raise ValueError(f"{dst} differs from generated data")
    else:
        with dst.open("x") as f:f.write(text)
    print(dst,dst.stat().st_size,"bytes")

def emit(i,size):
    write_once(DEST/f"RaisedL{i}.lean",generate(i,size))

def emit_join():
    text=generate_join()
    missing=[name for name in LEAVES if not (DEST/f"{name}.lean").is_file()]
    if missing:
        raise ValueError(f"{len(missing)} missing leaf sources in {DEST}, starting with {missing[0]}")
    write_once(DEST/"RaisedJoin.lean",text)
