"""Combine the certified groups of nodes in the raised-stream comparison."""
import re

from fixed_offer.fixed_chunks import GENERATED, lean_list, node_costs, parse_leaf
from fixed_offer.fixed_fast_bins import tuple_lean
from fixed_offer.fixed_leaf import DEST, balanced, write_once
from fixed_offer.fixed_nat_leaf import entry


def slices(nodes, size, index=34):
    """Split only within the node groups that already have ready proofs."""
    data = (GENERATED.parent / f'NodeProofs/C{index:03}.lean').read_text()
    parts = re.findall(r'def part(\d+) : List NodeInputs.Input := \[(.*?)\]\ntheorem valid\1 :',
                       data, re.S)
    start = 0
    for expected, (key, body) in enumerate(parts):
        coords = re.findall(r'⟨⟨(\d+),(\d+),', body)
        if int(key) != expected or not coords or any(
                (int(x), int(y)) != (nodes[start+i].x, nodes[start+i].y)
                for i, (x,y) in enumerate(coords)):
            raise ValueError(f'Unexpected C{index:03} part {key}')
        for offset in range(0, len(coords), size):
            count = min(size, len(coords)-offset)
            if count == len(coords):
                ps, proof = f'part{key}', f'valid{key}'
            else:
                ps = f'(part{key}.drop {offset}).take {count}'
                proof = (f'(fun p hp => valid{key} p '
                         '(List.mem_of_mem_drop (List.mem_of_mem_take hp)))')
            yield start+offset, ps, proof
        start += len(coords)
    if start != len(nodes):
        raise ValueError(f'C{index:03} coverage mismatch')


def generate(size, pilot, index=34):
    if size < 1:
        raise ValueError('The batch size must be positive')
    source = GENERATED / f'RaisedL{index}.lean'
    leaf = parse_leaf(source)
    runs = list(slices(leaf.nodes, size, index))
    cuts = [i for i, _, _ in runs] + [len(leaf.nodes)]
    costs = node_costs(leaf)
    entries = [entry(leaf, costs, cuts, b) for b in leaf.bins]
    out = [f"""module

public import ProphetSecretary.Proofs.Fixed.NodeProofs.C{index:03}

@[expose] public section
open Sharp.Fixed.Cert Sharp.Fixed.Cert.NodeProofs.C{index:03}
namespace RaisedWitness.PartsL{index}
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
def root : Root := {tuple_lean(leaf.root)}"""]
    groups = []
    for k in range(0, len(entries), 4):
        groups.append(f'es{k}')
        out += [f'def es{k} : List NatBins.Entry := {lean_list(entries[k:k+4])}',
                f'theorem ok{k} : es{k}.all (NatBins.valid box) = true := by decide +kernel']
    terminal = 144*(len(runs)+6)
    out += ['def es := '+balanced('HAppend.hAppend', groups),
            'theorem valid : es.all (NatBins.valid box) = true := by',
            '  simp only [es,List.all_append,Bool.and_true,' +
            ','.join('ok'+g[2:] for g in groups)+']',
            'theorem headerOK : header box root (es.map NatBins.Entry.bin) = true := by decide +kernel',
            f'theorem terminal : NatBins.terminal es {terminal} = true := by decide +kernel']
    segments, nodes = [], []
    for j,(i, ps, proof) in enumerate(runs):
        if pilot and j not in {0, 1, 2, 5, len(runs)//2, len(runs)-2, len(runs)-1}:
            continue
        x,y = leaf.nodes[i].x,leaf.nodes[cuts[j+1]-1].y
        left,right = 144*(6+j),144*(7+j)
        words = f'(ps{i}.map NodeInputs.Input.word)'
        ns = f'(ps{i}.map NodeInputs.Input.node)'
        nodes.append(ns)
        segments.append(f'seg{i}')
        out += [f'def ps{i} := {ps}',
                f'theorem edges{i} : NatBins.edges {y} {x} {words} = true := by decide +kernel',
                ('#time ' if pilot else '') +
                f'theorem run{i} : NatBins.runAll es {words} {left} {right} = true := by decide +kernel',
                f'theorem seg{i} : NatBins.Segment box es {ns} {x} {y} {left} {right} :=',
                f'  NodeInputs.segment (ps := ps{i}) valid {proof} edges{i} run{i}']
    if pilot:
        out += [f'#print axioms {segments[-1]}', f'end RaisedWitness.PartsL{index}']
    else:
        tail = source.read_text().split(f'def tL{index} :',1)[1]
        out += ['def ns : List Node := '+balanced('List.append',nodes),
                'def data : Leaf := ⟨box, root, ns, es.map NatBins.Entry.bin⟩',
                'theorem complete : data.check = true := by',
                f'  have h : NatBins.Segment box es ns 0 NatBins.S 864 {terminal} :=',
                '    '+balanced('NatBins.join',segments),
                '  exact NatBins.finish headerOK valid terminal h',
                f'end RaisedWitness.PartsL{index}', 'namespace RaisedWitness',
                f'def dataL{index} : Leaf := PartsL{index}.data',
                f'theorem passL{index} : dataL{index}.check = true := PartsL{index}.complete',
                f'def tL{index} :{tail.rstrip()}']
    print(len(runs), 'batches,', terminal, 'final credit offset')
    return '\n'.join(out)+'\n'
