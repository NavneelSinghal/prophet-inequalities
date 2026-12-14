"""Link the two control lists to the budget for row 000."""
import re
from window_work import work, write


def layout(segments):
    coords = ",".join(f"({s},{v})" for s,v in segments)
    checks = []
    steps = []
    e = 4000
    for i,(s,v) in enumerate(segments):
        checks.append(f"theorem seg{i} : layoutOK input000.omega {e} [({s},{v})] = true := by decide +kernel")
        steps.append(f"layoutStep seg{i} (")
        e -= s
    assert e == 0
    proof = "\n  ".join(steps) + "rfl" + ")"*len(segments)
    return f"""
open Strip.BudgetChecks.B000

def partition000 : List (ℕ × ℕ) := [{coords}]
{chr(10).join(checks)}
theorem check000 : layoutOK input000.omega 4000 partition000 = true :=
  {proof}
"""


def attachment(branch, full):
    arg = "" if full else "(h : Run bound 4000 none bands)"
    witness = "linked" if full else "h"
    return f"""
namespace {branch}
theorem weights {arg} :
    NatControl.Weights (input000.full Strip.Saved.row000) 4000 bands :=
  {witness}.layoutWeights Strip.Saved.row000 (layout:=partition000) rfl check000
end {branch}
"""


def row000(src, full):
    ns = "Sharp.Windows.StripDP.NatControl.Row000"
    intro,body = src.split(f"namespace {ns}\n")
    intro = intro.replace("public import ProphetSecretary.Proofs.Windows.StripNatControlLink",
                          """public import ProphetSecretary.Proofs.Windows.StripNatWeights
public import ProphetSecretary.Proofs.Windows.BudgetChecks.B000""")
    segments = [(int(s),int(h)-int(b)) for s,h,b in re.findall(
        r"def band\d+ : Band := ⟨(\d+),\d+,(\d+),(\d+),",body)]
    count = len(segments)//2
    assert segments[:count] == segments[count:] and sum(s for s,_ in segments[:count]) == 4000
    body = body.split(f"end {ns}")[0]
    if not full:
        body = "\n".join(line for line in body.splitlines() if
                         line.startswith(("namespace ", "def ", "  ⟨","end ")))
    return (intro + f"namespace {ns}\n" + layout(segments[:count]) + body + "\n" +
            "".join(attachment(kind,full) for kind in ("Ordinary","Distinguished")) +
            f"end {ns}\n")
