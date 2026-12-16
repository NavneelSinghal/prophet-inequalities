"""Check the paper statements and index the Lean declarations and proofs."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT.parent / "latex"
# Each entry fixes the paper file, statement kind, text digest and Lean name.
FROZEN = json.loads((ROOT / "repro/statements.json").read_text())
LEAN = ROOT / "ProphetSecretary"
MAIN = {"fo": "free-order.tex", "ps": "main.tex"}
PAPERS_BY_KEY = {"fo": PAPERS / "free-order", "ps": PAPERS / "secretary"}
if ROOT.parent.name == "anc" and not PAPERS.exists():
    # An arXiv source archive contains one paper and the shared Lean project.
    folder = ROOT.parent.parent
    PAPERS_BY_KEY = {k: folder for k, main in MAIN.items() if (folder / main).is_file()}
    if len(PAPERS_BY_KEY) != 1:
        raise SystemExit("Expected one LaTeX entry point next to anc/")
SUPPORT = {"extra/root": "Sharp.FO.root_spec", "extra/finiteBellman": "Sharp.PS.bellman_value"}
RESULT = re.compile(r"\\begin\{(lemma|theorem|proposition|prop|corollary)\}")
ANNOTATION = re.compile(r"^/-- (.+?) · (.+?) -/\ntheorem (\w+)\b", re.M)


def check(ok, message):
    if not ok:
        raise SystemExit("ERROR: " + message)


def sources():
    results = {}
    files = {file: paper for paper, folder in PAPERS_BY_KEY.items()
             for file in folder.glob("*.tex")}
    if PAPERS.is_dir():
        check(set(files) == set(PAPERS.rglob("*.tex")), "unexpected LaTeX source")
    for file, paper in sorted(files.items()):
        path = file.name
        tex = file.read_text(encoding="utf-8")
        for match in RESULT.finditer(tex):
            kind = match[1]
            end = r"\end{" + kind + "}"
            block = tex[match.start():tex.index(end, match.end()) + len(end)]
            label = re.search(r"\\label\{([^}]+)\}", block)
            check(label, f"missing label in {path}")
            key = paper + "/" + label[1]
            check(key not in results, f"duplicate paper label {key}")
            if key == "ps/lem:insert":
                # The preceding paragraph defines the insertion experiment.
                setup = tex[:match.start()].rstrip().rsplit("\n\n", 1)[-1]
                check(setup.startswith("Fix a rule "), "missing insertion setup")
                block = setup + "\n\n" + block
            line = tex.count("\n", 0, match.start()) + 1
            source = f"{paper}/{path}:{line}"
            results[key] = (source, kind, block)
    expected = {k for k in FROZEN if k.split("/")[0] in PAPERS_BY_KEY}
    check(set(results) == expected, "paper labels differ from the frozen inventory")
    for key, (location, kind, block) in results.items():
        old, expected_kind, digest, _ = FROZEN[key]
        check(location.rsplit(":", 1)[0] == old, f"wrong source file for {key}")
        check(kind == expected_kind and hashlib.sha256(block.encode()).hexdigest() == digest,
              f"statement text changed for {key}")
    count = Counter(k.split("/")[0] for k in results)
    totals = Counter(k.split("/")[0] for k in FROZEN)
    check(totals == {"fo": 7, "ps": 71}, f"inventory changed {totals}")
    check(all(count[p] == totals[p] for p in PAPERS_BY_KEY), f"missing results {count}")
    return results


def annotation_key(location, description, full):
    """Check the source file, result kind, label and fully qualified Lean name."""
    if location == "Supporting target":
        key = "extra/" + description
        check(SUPPORT.get(key) == full, f"unexpected support target {full}")
        return key
    kind, label = description.split()
    key = location.split("/", 1)[0] + "/" + label
    check(key in FROZEN and FROZEN[key][:2] == [location, kind] and FROZEN[key][3] == full,
          f"wrong source, kind or Lean name for {key} ({full})")
    return key


def declarations():
    targets = {}
    annotations = {}
    modules = set()
    for path in sorted((LEAN / "Challenge").glob("*.lean")):
        modules.add(path.stem)
        text = path.read_text()
        namespaces = re.findall(r"^namespace (\S+)", text, re.M)
        check(len(namespaces) == 1, str(path))
        entries = list(ANNOTATION.finditer(text))
        check(len(entries) == len(re.findall(r"^theorem ", text, re.M)), str(path))
        for entry in entries:
            location, descr, name = entry.groups()
            full = namespaces[0] + "." + name
            key = annotation_key(location, descr, full)
            check(key not in targets, f"duplicate Lean entry {key}")
            line = text.count("\n", 0, entry.start(3)) + 1
            targets[key] = (full, path.relative_to(ROOT), line)
            annotations[key] = (location, descr)
    check(set(targets) == set(FROZEN) | set(SUPPORT), "unmapped source or support target")
    for root, sub in [(LEAN / "Challenge.lean", "Challenge"), (ROOT / "ProphetSecretary.lean", "Proofs")]:
        imports = set(re.findall(r"^public import ProphetSecretary\." + sub + r"\.(\w+)$",
                                 root.read_text(), re.M))
        check(modules <= imports, f"missing imports in {root}: {modules - imports}")
    config = json.loads((ROOT / "comparator.json").read_text())
    check(config["challenge_module"] == "ProphetSecretary.Challenge", "challenge module")
    check(config["solution_module"] == "ProphetSecretary", "solution module")
    check(config["definition_names"] == [], "definition holes")
    check(set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"},
          "axiom permissions")
    lean_names = [v[0] for v in targets.values()]
    check(len(set(lean_names)) == len(lean_names), "duplicate Lean name")
    check(sorted(lean_names) == sorted(config["theorem_names"]), "Comparator target mismatch")
    return targets, annotations


def paper_order(src):
    """Read the section and theorem counters in the order of the LaTeX inputs."""
    # The secretary paper shares its theorem counter with examples and remarks.
    token = re.compile(r"\\input\{([^}]+)\}|\\appendix\b|\\section\{|"
                       r"\\begin\{(theorem|proposition|prop|lemma|corollary|definition|example|remark)\}")
    result = {}
    locations = {v[0]: k for k, v in src.items()}
    for paper, folder in PAPERS_BY_KEY.items():
        appendix = False
        section = number = 0

        def visit(name):
            nonlocal section, number, appendix
            text = (folder / name).read_text()
            for item in token.finditer(text):
                if item[1]:
                    visit(item[1] + ("" if item[1].endswith(".tex") else ".tex"))
                elif item[0] == r"\appendix":
                    appendix = True
                    section = number = 0
                elif item[2]:
                    number += 1
                    line = text.count("\n", 0, item.start()) + 1
                    key = locations.get(f"{paper}/{name}:{line}")
                    if key:
                        kind = "Proposition" if item[2] == "prop" else item[2].title()
                        part = chr(64 + section) if appendix else str(section)
                        num = str(number) if paper == "fo" else f"{part}.{number}"
                        result[key] = f"{kind} {num}"
                else:
                    section += 1
                    if paper != "fo":
                        number = 0

        visit(MAIN[paper])
    check(set(result) == set(src), "incomplete paper index")
    return result


def proof_locations(targets, annotations):
    proofs = {}
    for path in (LEAN / "Proofs").glob("*.lean"):
        text = path.read_text()
        namespace = re.search(r"^namespace (\S+)", text, re.M)
        if not namespace:
            continue
        for entry in ANNOTATION.finditer(text):
            name = namespace[1] + "." + entry[3]
            check(name not in proofs, f"duplicate proof {name}")
            line = text.count("\n", 0, entry.start(3)) + 1
            location, descr = entry[1], entry[2]
            key = annotation_key(location, descr, name)
            check((location, descr) == annotations[key], f"conflicting annotations for {name}")
            check(key in targets and targets[key][0] == name, f"incorrect proof for {key}")
            proofs[name] = path.relative_to(ROOT), line
    check(set(proofs) == {name for name, _, _ in targets.values()}, "missing solution proof")
    return proofs


def paper_proofs(src):
    """Locate immediate, deferred and section-length proofs in the supplied papers."""
    links = {key: [] for key in src}
    sections = {
        "fo/smallclockprop": [("Analysis", "smallclock")],
        "fo/bigclockprop": [("Analysis", "biganalytic")],
        "ps/win:finite": [("Appendix B", "win:num")],
        "ps/thm:fixed": [("Setup", "sec:fixed"), ("Direct", "sec:affine"), ("Raised", "sec:raised")],
        "ps/prop:upper": [("Construction", "sec:upper"), ("Data", "app:data")],
        "ps/prop:all-rates": [("Common", "sec:common"), ("Middle", "sec:critical"),
                              ("Schedule", "app:critical-schedule")],
    }
    supplements = {
        "ps/thm:restricted": ("Appendix A", "app:witness"),
        "ps/lem:mass": ("Appendix C", "cap:num"),
        "ps/ran:finite": ("Appendix D", "ran:num"),
    }
    for paper, folder in PAPERS_BY_KEY.items():
        files = {f: f.read_text() for f in sorted(folder.glob("*.tex"))}
        labels = {}
        immediate = {}
        for path, text in files.items():
            rel = Path(os.path.relpath(path, ROOT)).as_posix()
            for m in re.finditer(r"\\label\{([^}]+)\}", text):
                check(m[1] not in labels, f"duplicate label {m[1]} in {paper}")
                labels[m[1]] = (rel, text.count("\n", 0, m.start()) + 1)
            for m in RESULT.finditer(text):
                end = r"\end{" + m[1] + "}"
                after = text.index(end, m.end()) + len(end)
                key = paper + "/" + re.search(r"\\label\{([^}]+)\}", text[m.start():after])[1]
                proof = re.match(r"\}?\s*(\\begin\{proof\})(?!\[)", text[after:])
                if proof:
                    immediate[path, after + proof.start(1)] = key
            for m in re.finditer(r"\\begin\{proof\}(?:\[([^\]]*)\])?", text):
                if m[1]:
                    ref = re.search(r"\\ref\{([^}]+)\}", m[1])
                    check(ref, f"unidentified proof heading in {path.name}")
                    key = paper + "/" + ref[1]
                else:
                    key = immediate.get((path, m.start()))
                line = text.count("\n", 0, m.start()) + 1
                check(key in src, f"unmapped proof at {path.name}:{line}")
                check(text.find(r"\end{proof}", m.end()) >= 0, f"unterminated proof for {key}")
                title = f"{path.name}:{line}"
                if key == "fo/main":
                    title = "Lower" if "lower bound" in m[1] else "Upper"
                links[key].append((title, rel, line))
        for key, entries in sections.items():
            if key.startswith(paper + "/"):
                links[key] = [(title, *labels[label]) for title, label in entries] + links[key]
        for key, (title, label) in supplements.items():
            if key.startswith(paper + "/"):
                links[key].append((title, *labels[label]))
    for key, entries in links.items():
        expected = len(sections.get(key, [])) + int(key in supplements)
        if key not in {"ps/win:finite", "ps/thm:fixed", "ps/prop:upper", "ps/prop:all-rates"}:
            expected += 2 if key == "fo/main" else 1
        check(len(entries) == expected, f"unexpected number of paper proofs for {key}")
    return links


def table(src, targets, proofs, order, arguments):
    print("# Theorem index\n")
    titles = {"fo": "Free order", "ps": "Prophet secretary", "extra": "Supporting results"}
    papers = [*PAPERS_BY_KEY, "extra"]
    print(" · ".join(f"[{titles[p]}](#{titles[p].lower().replace(' ', '-')})" for p in papers))
    print("\nThe first two columns link to the statement and the argument in the paper. "
          "The Lean proof and the reference declaration are in separate modules. "
          "Lean comments identify results by file and LaTeX label.\n")
    header = "| Result | Paper proof | Lean proof | Reference | Key |\n|---|---|---|---|---|"
    part_titles = {
        "ps/thm:main": "Part I. Reduction to one constant and IID draws",
        "ps/thm:ratio": "Part II. Evaluation of the sharp ratio",
    }
    order.update({"extra/root": "Root bracket", "extra/finiteBellman": "Finite Bellman recursion"})
    for paper in papers:
        print(f"## {titles[paper]}")
        if paper != "ps":
            print()
            print(header)
        for key, result in order.items():
            if not key.startswith(paper + "/"):
                continue
            if key in part_titles:
                print(f"\n### {part_titles[key]}\n")
                print(header)
            full, path, line = targets[key]
            argument = "—"
            if key in src:
                name, number = src[key][0].split("/", 1)[1].rsplit(":", 1)
                link = Path(os.path.relpath(PAPERS_BY_KEY[paper] / name, ROOT)).as_posix()
                result = f"[{result}]({link}#L{number})"
                argument = " · ".join(f"[{title}]({pathref}#L{n})" for title, pathref, n in arguments[key])
            proof, start = proofs[full]
            print(f"| {result} | {argument} | [{full}]({proof}#L{start}) "
                  f"| [{path.stem}:{line}]({path}#L{line}) | `{key}` |")
        print()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--show", metavar="PAPER/LABEL", help="print a TeX statement from the papers")
    mode.add_argument("--table", action="store_true", help="write the Markdown index to stdout")
    mode.add_argument("--axioms", action="store_true", help="emit Lean commands for every solution target")
    args = parser.parse_args()
    src = sources()
    targets, annotations = declarations()
    proofs = proof_locations(targets, annotations)
    arguments = paper_proofs(src)
    order = paper_order(src)
    if args.show:
        check(args.show in src, "unknown statement key for these sources")
        print(src[args.show][0], targets[args.show][0])
        print(src[args.show][2])
        for label, path, number in arguments[args.show]:
            print(label, f"{path}:{number}")
        full, reference, line = targets[args.show]
        proof, start = proofs[full]
        print("Lean proof", f"{proof}:{start}")
        print("Reference", f"{reference}:{line}")
    elif args.table:
        table(src, targets, proofs, order, arguments)
    elif args.axioms:
        print("import ProphetSecretary")
        for name, _, _ in targets.values():
            print("#print axioms", name)
    else:
        print(f"Checked {len(src)} LaTeX statements against their SHA-256 digests.")
        print(f"Located paper proofs for {len(arguments)} results and checked all 78 Lean mappings.")
        print("80 Comparator targets including 2 supporting results. No definition holes.")
        print("This check does not establish mathematical equivalence between LaTeX and Lean.")


if __name__ == "__main__":
    main()
