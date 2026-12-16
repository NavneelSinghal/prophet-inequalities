"""Emit the Taylor step proofs for one anchor calculation."""
import argparse
import json
from pathlib import Path
from iid_certificates.middle_check import S, Q, compute, field, pt
from iid_certificates.middle_cost import graph, evaluate
from iid_certificates.middle_cost import PACKED, balanced, pack


def subproofs(names, proof):
    if len(names) == 1:
        yield names[0], proof
    else:
        split = len(names)//2
        yield from subproofs(names[:split], f"(splitBoth {proof}).1")
        yield from subproofs(names[split:], f"(splitBoth {proof}).2")


def expression(node):
    op, a, *args = node
    if op == "state":
        return f"Expr.state {a}"
    if op == "const":
        return f"Expr.num ({a})"
    if op == "time":
        return "Expr.time"
    return "Expr." + ("ex" if op == "exp" else op) + " " + " ".join(
        f"e{k}" for k in (a, *args))


def table(nodes, roots, first, prefix, t, box, depth, time, initial):
    print(f"namespace {prefix}")
    n = len(roots)
    state = compute(field(first, 0), box, t, depth)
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
        if op == "const":
            print(f"def v{i} := Series.const (Q.exact ({a}))")
        elif op == "state":
            print(f"def v{i} := x{a}")
        elif op == "time":
            print(f"def v{i} := Series.time {t}")
        else:
            row(f"v{i}", series)
            fn = {"exp": f"ex {depth-1}", "div": f"div {depth-1}"}.get(op, op)
            operands = " ".join(f"v{k}" for k in (a, *args))
            checks[f"r{i}"] = f"equalRow {depth} v{i} (Series.{fn} {operands})"
    for i, root in enumerate(roots):
        assert state[i][1:] == [v.by(j+1) for j, v in enumerate(values[root])]
        checks[f"u{i}"] = f"updateRow x{i} v{root} {depth}"

    refs = {}
    for start in range(0, len(checks), 8):
        keys = list(checks)[start:start+8]
        check = balanced([f"({checks[k]})" for k in keys])
        print(f"theorem batch{start} : {check} = true := by decide +kernel")
        refs.update(subproofs(keys, f"batch{start}"))

    F = "Fields.first" if first else "Fields.second"
    print(f"theorem done : ∀ i, Updated {depth} {time} X {initial} {F} i := by")
    for i, node in enumerate(nodes):
        op, a, *args = node
        fn = {"state": f"state (i := {a})", "time": "time",
              "const": f"num (v := {a})"}.get(op)
        if fn is None:
            operands = " ".join(f"h{k}" for k in (a, *args))
            fn = f"{'ex' if op=='exp' else op} {operands} {refs[f'r{i}']}"
        print(f"  have h{i} : Row {depth} {time} X e{i} v{i} := Rows.{fn}")
    print("  intro i\n  fin_cases i")
    for i, root in enumerate(roots):
        print(f"  · exact updated (F := {F}) (B := {initial}) (i := {i}) h{root} "
              f"{refs[f'z{i}']} {refs[f'u{i}']}")
    print(f"end {prefix}")


def anchor_step(name, first, index):
    k = ("Left", "MiddlePoint", "Right").index(name)-1
    rows = json.loads(Path(f".lake/window-work/anchor-stage-{k}.json").read_text())
    phase, j, triple = rows[index if first else 32+index]
    assert phase == first and j == index
    start, whole, end = [[Q(*v) for v in vector] for vector in triple]
    nodes, roots = graph(first, 0)
    fieldname, hull, tag = ("Fields.first", "U", "f") if first else ("Fields.second", "V", "s")
    s, p = f"{tag}Step{index}", f"{tag}{index}"
    ns = f"Proof{p}"
    print(f"namespace {ns}")
    print("theorem splitBoth {x y : Bool} (h : Bool.and x y = true) : "
          "x = true ∧ y = true := by cases x <;> cases y <;> simp_all")
    print(PACKED)
    for i, node in enumerate(nodes):
        print(f"def e{i} : Expr {len(roots)} := {expression(node)}")
    dt = S//32
    table(nodes, roots, first, "Center", pt(index*dt), start, 19, f"(Q.exact {p}.t)", f"{p}.box")
    table(nodes, roots, first, "Whole", Q(index*dt,(index+1)*dt), whole, 20, f"({s}.T {p})", f"{s}.whole")
    print(f"end {ns}")
    print(f"theorem checked_{tag}Ok{index} : chain {fieldname} {hull} {tag}{index+1} {p} [{s}] = true :=")
    print(f"  single_chain (Rows.replay_sound (s := {s}) (p := {p}) {ns}.Center.done {ns}.Whole.done")
    print("    (by decide +kernel)) (by decide +kernel)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("name", choices=["Left","MiddlePoint","Right"])
    parser.add_argument("phase", choices=["first","second"])
    parser.add_argument("steps", type=int, nargs="+", choices=range(32))
    args = parser.parse_args()
    print(f"""module
public import ProphetSecretary.Proofs.IID.MiddleTapeRows
public import ProphetSecretary.Proofs.IID.MiddleChecks.{args.name}Data
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Sharp.IID.Middle Sharp.IID.Middle.Model Sharp.IID.Middle.Model.Rows
namespace Sharp.IID.Middle.Checks.{args.name}
""")
    for i in args.steps:
        anchor_step(args.name, args.phase == "first", i)
    print(f"end Sharp.IID.Middle.Checks.{args.name}")
