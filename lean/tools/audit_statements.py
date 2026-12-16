"""Check the paper statements and index the Lean declarations and proofs."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT.parent / "latex"
FROZEN = json.loads((ROOT / "repro/statements.json").read_text())
# The stream approximation now precedes the restricted comparison in Section 2.
# Keep the original locations for checking annotations in the Lean sources.
MOVED = {"ps/lem:slots": "ps/intro.tex", "ps/at:universal": "ps/intro.tex"}
LEAN = ROOT / "ProphetSecretary"
PREFIXES = {
    "free-order/": "fo",
    "secretary/": "ps",
    "companion/": "iid",
}
SUPPORT = {"extra/root": "Sharp.FO.root_spec", "extra/finiteBellman": "Sharp.PS.bellman_value"}
RESULT = re.compile(r"\\begin\{(lemma|theorem|proposition|prop|corollary)\}")
ANNOTATION = re.compile(r"^/-- (.+?) · (.+?) -/\ntheorem (\w+)\b", re.M)


def check(ok, message):
    if not ok:
        raise SystemExit("ERROR: " + message)


def sources():
    results = {}
    frozen_text = {}
    for file in sorted(PAPERS.rglob("*.tex")):
        path = file.relative_to(PAPERS).as_posix()
        tex = file.read_text(encoding="utf-8")
        for match in RESULT.finditer(tex):
            prefix = next((p for p in PREFIXES if path.startswith(p)), None)
            check(prefix is not None, f"unclassified result in {path}")
            paper = PREFIXES[prefix]
            kind = match[1]
            end = r"\end{" + kind + "}"
            block = tex[match.start():tex.index(end, match.end()) + len(end)]
            label = re.search(r"\\label\{([^}]+)\}", block)
            check(label, f"missing label in {path}")
            key = paper + "/" + label[1]
            check(key not in results, f"duplicate paper label {key}")
            # The insertion experiment now immediately precedes the lemma.
            # The freestanding conclusion starts "For" in place of "Then, for".
            # Require exactly this edit and restore the original text solely
            # for the frozen digest. Return the current text for --show.
            if key == "iid/lem:insert":
                prefix_text = tex[:match.start()]
                check(prefix_text.endswith("\n\n"), "missing insertion setup")
                setup = prefix_text[:-2].rsplit("\n\n", 1)[-1]
                head, conclusion = block.split("\n", 1)
                check(conclusion.startswith("For every measurable region "), "unexpected insertion lemma opening")
                original = "Then, for" + conclusion[len("For"):]
                frozen_text[key] = head + "\n" + setup + "\n\n" + original
                block = setup + "\n\n" + block
            line = tex.count("\n", 0, match.start()) + 1
            source = f"{paper}/{path[len(prefix):]}:{line}"
            results[key] = (source, kind, block)
    check(set(results) == set(FROZEN), "paper labels differ from the frozen inventory")
    for key, (location, kind, block) in results.items():
        old, expected_kind, digest = FROZEN[key]
        expected_file = MOVED.get(key, old.rsplit(":", 1)[0])
        check(location.rsplit(":", 1)[0] == expected_file, f"wrong source file for {key}")
        block = frozen_text.get(key, block)
        check(kind == expected_kind and hashlib.sha256(block.encode()).hexdigest() == digest,
              f"statement text changed for {key}")
    count = Counter(k.split("/")[0] for k in results)
    check(count == {"fo": 7, "ps": 53, "iid": 18}, f"inventory changed {count}")
    return results


def declarations(src):
    targets = {}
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
            if location == "Supporting target":
                key = "extra/" + descr
                check(SUPPORT.get(key) == full, f"unexpected support target {full}")
            else:
                kind, label = descr.split()
                key = location.split("/")[0] + "/" + label
                check(key in src and FROZEN[key][:2] == [location, kind], f"wrong source for {full}")
            check(key not in targets, f"duplicate Lean entry {key}")
            line = text.count("\n", 0, entry.start(3)) + 1
            targets[key] = (full, path.relative_to(ROOT), line)
    check(set(targets) == set(src) | set(SUPPORT), "unmapped source or support target")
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
    return targets


def paper_order(src):
    """Read the section and theorem counters in the order of the LaTeX inputs."""
    main = {
        "fo": "free-order.tex",
        "ps": "main.tex",
        "iid": "prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex",
    }
    # The secretary paper shares its theorem counter with examples and remarks.
    token = re.compile(r"\\input\{([^}]+)\}|\\section\{|"
                       r"\\begin\{(theorem|proposition|prop|lemma|corollary|definition|example|remark)\}")
    result = {}
    locations = {v[0]: k for k, v in src.items()}
    for folder, paper in PREFIXES.items():
        section = number = 0

        def visit(name):
            nonlocal section, number
            text = (PAPERS / folder / name).read_text()
            for item in token.finditer(text):
                if item[1]:
                    visit(item[1] + ("" if item[1].endswith(".tex") else ".tex"))
                elif item[2]:
                    number += 1
                    line = text.count("\n", 0, item.start()) + 1
                    key = locations.get(f"{paper}/{name}:{line}")
                    if key:
                        kind = "Proposition" if item[2] == "prop" else item[2].title()
                        num = str(number) if paper == "fo" else f"{section}.{number}"
                        result[key] = f"{kind} {num}"
                else:
                    section += 1
                    if paper != "fo":
                        number = 0

        visit(main[paper])
    check(set(result) == set(src), "incomplete paper index")
    return result


def table(src, targets):
    print("# Theorem index\n")
    print("[Free order](#free-order) · [Prophet secretary](#prophet-secretary) · "
          "[Companion](#companion) · [Supporting results](#supporting-results)\n")
    print("The results appear in manuscript order. The proof links open the solution files. "
          "The reference links open the matching declarations in the separate challenge modules. "
          "The numbers after filenames are source lines.\n")
    print("To print a statement by key, run the following command from `lean/`.\n")
    print("```sh\npython3 -B tools/audit_statements.py --show ps/thm:main\n```\n")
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
            proofs[name] = path.relative_to(ROOT), line
    order = paper_order(src)
    order.update({"extra/root": "Root bracket", "extra/finiteBellman": "Finite Bellman recursion"})
    titles = {"fo": "Free order", "ps": "Prophet secretary", "iid": "Companion", "extra": "Supporting results"}
    for prefix, paper in [*PREFIXES.items(), ("", "extra")]:
        print(f"## {titles[paper]}\n")
        print("| Result | LaTeX | Lean proof | Reference | Key |\n|---|---|---|---|---|")
        for key, result in order.items():
            if not key.startswith(paper + "/"):
                continue
            full, path, line = targets[key]
            location = "—"
            if key in src:
                name, number = src[key][0].split("/", 1)[1].rsplit(":", 1)
                location = f"[{name}:{number}](../latex/{prefix}{name}#L{number})"
            check(full in proofs, f"missing proof file for {full}")
            proof, start = proofs[full]
            print(f"| {result} | {location} | [{full}]({proof}#L{start}) "
                  f"({proof.stem}:{start}) | [{path.stem}:{line}]({path}#L{line}) | {key} |")
        print()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--show", metavar="PAPER/LABEL", help="print a TeX statement from the papers")
    mode.add_argument("--table", action="store_true", help="write the Markdown index to stdout")
    mode.add_argument("--axioms", action="store_true", help="emit Lean commands for every solution target")
    args = parser.parse_args()
    src = sources()
    targets = declarations(src)
    if args.show:
        check(args.show in src, "expected a key such as ps/thm:main")
        print(src[args.show][0], targets[args.show][0])
        print(src[args.show][2])
    elif args.table:
        table(src, targets)
    elif args.axioms:
        print("import ProphetSecretary")
        for name, _, _ in targets.values():
            print("#print axioms", name)
    else:
        print("All 78 frozen digests verified, restoring the original wording and layout of iid/lem:insert.")
        print("78 source results mapped once each (7 free order, 53 secretary, 18 companion).")
        print("80 Comparator targets including 2 supporting results. No definition holes.")
        print("This check does not establish mathematical equivalence between LaTeX and Lean.")


if __name__ == "__main__":
    main()
