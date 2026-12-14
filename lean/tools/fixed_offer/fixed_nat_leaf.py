"""Encode the raised-stream node inputs and the packed bin comparisons."""

from fixed_cert import S
from fixed_offer.fixed_chunks import GENERATED, boundary_credits, lean_list, node_costs, parse_leaf, prepared_values
from fixed_offer.fixed_fast_bins import params, row, tuple_lean
from fixed_offer.fixed_leaf import DEST, balanced, write_once


def pack(fields):
    if not all(0 <= v < 1 << 144 for v in fields):
        raise ValueError("invalid unsigned 144-bit field")
    return sum(v << (144*i) for i, v in enumerate(fields))


def entry(leaf, costs, cuts, b):
    p, w, slope, offset, theta, err = params(leaf, b)
    if p <= 0:
        raise ValueError("nonpositive probability denominator")
    credits = boundary_credits(leaf, costs, b, cuts)
    word = pack([p, w, slope, offset+S, theta, err, *(credits[i] for i in cuts)])
    return f"⟨{b.lean()},0x{word:x}⟩"


def generate(idx, size=None, test=False):
    source = GENERATED/f"RaisedL{idx}.lean"
    leaf = parse_leaf(source)
    n = len(leaf.nodes)
    costs = node_costs(leaf)
    if size is None:
        # Bound reductions for each runAll declaration independently.
        size = min(256, 1 << max(0, (1024//len(leaf.bins)).bit_length()-1))
    if size < 1:
        raise ValueError("expected positive chunk size")
    cuts = [*range(0, n, size), n]
    key = f"L{idx}"
    module = f"NodeProofs.C{idx:03}"
    imports = "CertNodeInputs" if test else module
    out = [f"""module

public import ProphetSecretary.Proofs.Fixed.{imports}

@[expose] public section
open Sharp.Fixed.Cert
namespace RaisedWitness
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Parts{key}"""]
    if test:
        values = prepared_values(leaf, costs, 0, n)
        data = lean_list(f"⟨{node.lean()},0x{pack(row(leaf,node,v)):x}⟩"
                         for node, v in zip(leaf.nodes, values, strict=True))
        out += [f"def box : Box := {leaf.box()}", f"def inputs : List NodeInputs.Input := {data}"]
    else:
        out.append(f"open Sharp.Fixed.Cert.{module}")
    out.append(f"def root : Root := {tuple_lean(leaf.root)}")
    entries = [entry(leaf, costs, cuts, b) for b in leaf.bins]
    groups = []
    for k in range(0, len(entries), 4):
        groups.append(f"es{k}")
        out += [f"def es{k} : List NatBins.Entry := {lean_list(entries[k:k+4])}",
                f"theorem ok{k} : es{k}.all (NatBins.valid box) = true := by decide +kernel"]
    out.append("def es : List NatBins.Entry := "+balanced("HAppend.hAppend", groups))
    if len(groups) == 1:
        out.append("theorem valid : es.all (NatBins.valid box) = true := ok0")
    else:
        out.append("theorem valid : es.all (NatBins.valid box) = true := by")
        out.append("  simp only [es,List.all_append,Bool.and_true," +
                   ",".join("ok"+g[2:] for g in groups)+"]")
    last = 144*(5+len(cuts))
    out += ["theorem headerOK : header box root (es.map NatBins.Entry.bin) = true := by decide +kernel",
            f"theorem terminal : NatBins.terminal es {last} = true := by decide +kernel"]
    segments, nodes = [], []
    checked = "checks" if test else f"Sharp.Fixed.Cert.{module}.checks"
    for j, (i, end) in enumerate(zip(cuts, cuts[1:])):
        x, y = leaf.nodes[i].x, leaf.nodes[end-1].y
        left, right = 144*(6+j), 144*(7+j)
        if size >= n:
            ps = "inputs"
            proof = checked
        else:
            ps = f"ps{i}"
            out.append(f"def {ps} := (inputs.drop {i}).take {end-i}")
            proof = f"(fun p hp => {checked} p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))"
        nodes.append(f"({ps}.map NodeInputs.Input.node)")
        words = f"({ps}.map NodeInputs.Input.word)"
        out += [f"theorem edges{i} : NatBins.edges {y} {x} {words} = true := by decide +kernel",
                f"theorem run{i} : NatBins.runAll es {words} {left} {right} = true := by decide +kernel"]
        segments.append(f"(NodeInputs.segment valid {proof} edges{i} run{i})")
    out.append(f"def ns : List Node := {balanced('List.append', nodes)}")
    out.append("def data : Leaf := ⟨box, root, ns, es.map NatBins.Entry.bin⟩")
    hyp = " (checks : ∀ p ∈ inputs, NodeInputs.ready box p)" if test else ""
    out += [f"theorem complete{hyp} : data.check = true := by",
            f"  have h : NatBins.Segment box es ns 0 NatBins.S 864 {last} :=",
            "    "+balanced("NatBins.join", segments),
            "  exact NatBins.finish headerOK valid terminal h",
            f"end Parts{key}"]
    if test:
        out += [f"#print axioms Parts{key}.complete", "end RaisedWitness"]
    else:
        tail = source.read_text().split(f"def t{key} :", 1)[1]
        out += [f"def data{key} : Leaf := Parts{key}.data",
                f"theorem pass{key} : data{key}.check = true := Parts{key}.complete",
                f"def t{key} :{tail.rstrip()}"]
    return "\n".join(out)+"\n"
