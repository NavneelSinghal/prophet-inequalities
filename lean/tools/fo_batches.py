"""Group the free-order rectangle certificates for verification in Lean."""
from pathlib import Path
from fo_large import rows, certificate, group_text, polygon, lit, U

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "ProphetSecretary/Proofs/FO/Checks"


def groups(lines):
    batch, size = [], 0
    for row, line in enumerate(lines, 1):
        m = sum(map(int, line.split()[6:8])) + 17
        pairs = m*(m+1)//2
        if size+pairs > 80000 and batch:
            yield batch
            batch, size = [], 0
        batch.append(row)
        size += pairs
    if batch:
        yield batch


def write_once(path, text):
    if path.exists():
        if path.read_text() != text:
            raise ValueError(f"{path} differs from regenerated data")
    else:
        with path.open('x') as out:
            out.write(text)


def other_text(index, lines, ids):
    prelude = f"""module

public import ProphetSecretary.Proofs.FO.LargeCoverRects
import ProphetSecretary.Proofs.FO.LargeLists
import ProphetSecretary.Proofs.FO.Checks.Bounds{index:03d}

/-! Each rectangle gets a proof from its own polygon and suffix bounds. -/
namespace Sharp.FO.Large
set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    parts = [prelude]
    for i in ids:
        r = list(map(int, lines[i-1].split()))
        pieces, count = r[6:8]
        _, _, params, fs = polygon(r[1]*U, r[3]*U, [v*U for v in r[8:8+count]], pieces)
        fs.extend([(0,0,0)]*17)
        vals = ",\n  ".join(map(lit, fs))
        parts.append(f"""
private def faces{i} : List Face := [
  {vals}]

public theorem valid{i} : rect{i}.Valid := by
  refine rect_by_list (m := {len(fs)}) {lit(params)} faces{i} dp{i} ?_ ?_
  · decide +kernel
  · decide +kernel
""")
    return "".join(parts)+"\nend Sharp.FO.Large\n"
