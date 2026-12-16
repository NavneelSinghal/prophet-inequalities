"""Emit the Taylor step proofs for a cell of the middle-rate interval."""
from functools import lru_cache
import json
from pathlib import Path
from iid_certificates.middle_check import S, Q, compute, field, pt
from iid_certificates.middle_cost import graph, evaluate
from iid_certificates.middle_cost import PACKED, balanced, pack
from middle_verified import expression, subproofs


@lru_cache(None)
def cells():
    return [c for i in range(300, 550, 5) for c in json.loads(
        Path(f".lake/window-work/middle-stage-{i}.json").read_text())]


def simplify(nodes):
    """Keep the original expression indices for Row proofs. Share the
    computed series using only identities proved in MiddleTapeRows."""
    outputs = {}
    alias, rules = [], []
    zero = nodes.index(("const", 0))
    for i, node in enumerate(nodes):
        op = node[0]
        if op in ("const", "state", "time"):
            alias.append(i)
            rules.append(None)
            continue
        args = tuple(alias[k] for k in node[1:])
        if op == "neg" and args[0] == zero:
            rules.append("neg_zero")
            alias.append(zero)
        elif op in ("add", "mul") and zero in args:
            rules.append(f"zero_{op}" if args[0] == zero else f"{op}_zero")
            alias.append(zero if op == "mul" else args[0] if args[1] == zero else args[1])
        else:
            rules.append(None)
            alias.append(outputs.setdefault((op, *args), i))
    return alias, rules


def table(nodes, roots, first, order, F, prefix, t, box, depth, time, initial):
    print(f"namespace {prefix}")
    n = len(roots)
    state = compute(field(first, order), box, t, depth)
    alias, rules = simplify(nodes)
    checks = {}
    values = []

    def row(name, series):
        print(pack(f"def {name} : Series := readRow #[" + ",".join(map(str, series)) + "]"))

    for i, series in enumerate(state):
        row(f"x{i}", series)
        checks[f"z{i}"] = f"equalQ (x{i} 0) {box[i]}"
    print(f"def X : Fin {n} → Series := ![" + ",".join(f"x{i}" for i in range(n)) + "]")
    for i, node in enumerate(nodes):
        op, a, *args = node
        series = evaluate(node, values, depth, t, state)
        values.append(series)
        if alias[i] != i:
            assert series == values[alias[i]]
            continue
        if op == "const":
            print(f"def v{i} := Series.const (Q.exact ({a}))")
        elif op == "state":
            print(f"def v{i} := x{a}")
        elif op == "time":
            print(f"def v{i} := Series.time {t}")
        else:
            row(f"v{i}", series)
            fn = {"exp": f"ex {depth-1}", "div": f"div {depth-1}"}.get(op, op)
            operands = " ".join(f"v{alias[k]}" for k in (a, *args))
            checks[f"r{i}"] = f"equalRow {depth} v{i} (Series.{fn} {operands})"
    for i, root in enumerate(roots):
        assert state[i][1:] == [v.by(j+1) for j, v in enumerate(values[root])]
        checks[f"u{i}"] = f"updateRow x{i} v{alias[root]} {depth}"

    refs = {}
    for start in range(0, len(checks), 32):
        keys = list(checks)[start:start+32]
        check = balanced([f"({checks[k]})" for k in keys])
        print(f"theorem batch{start} : {check} = true := by decide +kernel")
        refs.update(subproofs(keys, f"batch{start}"))

    print(f"theorem done : ∀ i, Updated {depth} {time} X {initial} {F} i := by")
    for i, node in enumerate(nodes):
        op, a, *args = node
        fn = {"state": f"state (i := {a})", "time": "time",
              "const": f"num (v := {a})"}.get(op)
        if fn is None:
            operands = " ".join(f"h{k}" for k in (a, *args))
            if rules[i]:
                fn = f"{rules[i]} {operands}"
            else:
                fn = f"{'ex' if op=='exp' else op} {operands} {refs[f'r{alias[i]}']}"
        print(f"  have h{i} : Row {depth} {time} X e{i} v{alias[i]} := Rows.{fn}")
    print("  intro i\n  fin_cases i")
    for i, root in enumerate(roots):
        print(f"  · exact updated (F := {F}) (B := {initial}) (i := {i}) h{root} "
              f"{refs[f'z{i}']} {refs[f'u{i}']}")
    print(f"end {prefix}")
    return state


def step(rows, order, prefix, first, index):
    phase, j, triple = rows[index if first else 4+index]
    assert phase == first and j == index
    start, whole, end = [[Q(*v) for v in vector] for vector in triple]
    nodes, roots = graph(first, order)
    F, hull, tag = ("Fields.first", "U", "f") if first else ("Fields.second", "V", "s")
    for _ in range(order):
        F = f"(Expr.augment {F})"
    hull, tag = prefix + hull, prefix + tag
    s, p = f"{tag}Step{index}", f"{tag}{index}"
    ns = f"Proof{p}"
    print(f"namespace {ns}")
    print("theorem splitBoth {x y : Bool} (h : Bool.and x y = true) : "
          "x = true ∧ y = true := by cases x <;> cases y <;> simp_all")
    print(PACKED)
    for i, node in enumerate(nodes):
        print(f"def e{i} : Expr {len(roots)} := {expression(node)}")
    dt = S//4
    c = table(nodes, roots, first, order, F, "Center", pt(index*dt), start,
              6, f"(Q.exact {p}.t)", f"{p}.box")
    w = table(nodes, roots, first, order, F, "Whole", Q(index*dt,(index+1)*dt),
              whole, 7, f"({s}.T {p})", f"{s}.whole")
    for i, y in enumerate(end):
        v = w[i][7]
        for u in reversed(c[i]):
            v = u + pt(dt)*v
        assert v == y
    print(f"end {ns}")
    print(f"theorem checked_{tag}Ok{index} : chain {F} {hull} {tag}{index+1} {p} [{s}] = true :=")
    print(f"  single_chain (Rows.replay_sound (s := {s}) (p := {p}) {ns}.Center.done {ns}.Whole.done")
    print("    (by decide +kernel)) (by decide +kernel)")


def emit(name, index):
    num = int(name[4:])
    assert name == f"Cell{num:03}" and 0 <= num < 215 and 0 <= index < 4
    _, _, _, order, _, rows, mid = cells()[num]
    print(f"""module
public import ProphetSecretary.Proofs.IID.MiddleTapeRows
public import ProphetSecretary.Proofs.IID.MiddleChecks.{name}Data
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Sharp.IID.Middle Sharp.IID.Middle.Model Sharp.IID.Middle.Model.Rows
namespace Sharp.IID.Middle.Checks.{name}
""")
    for first in (True, False):
        step(rows, order, "", first, index)
    if mid:
        for first in (True, False):
            step(mid[1], 0, "m", first, index)
    print(f"end Sharp.IID.Middle.Checks.{name}")
