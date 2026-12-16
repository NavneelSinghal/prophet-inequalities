"""Generate the IID certificates from lean/inputs/secretary/iid/. Run from lean/."""

import json
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

sys.path.insert(0, str(Path("tools").absolute()))

from iid_certificates import anchor_proofs
import assemble_receipts
from iid_certificates import cell_proofs
from iid_certificates import common_check
from iid_certificates import iid_barrier
from iid_certificates import iid_batches
from iid_certificates import middle_batches
from iid_certificates import middle_cells
from iid_certificates import middle_check


def middle_inputs():
    # Recompute the witnesses even if the working directory already exists.
    # The table generators read these same JSON files as they emit the proofs.
    work = middle_batches.work
    work.mkdir(parents=True, exist_ok=True)
    tick = middle_check.S // 1000
    count = 0
    for i in range(300, 550, 5):
        rows = list(middle_cells.cells(i * tick, (i + 5) * tick, 405 <= i < 410))
        count += len(rows)
        anchor_proofs.write(work / f"middle-stage-{i}.json",
                            json.dumps(rows, separators=(",", ":")))
        if (i + 5) % 25 == 0:
            print(f"IID middle interval through {(i + 5) / 1000:.3f}, {count} cells", flush=True)
    assert count == 215
    for k, rows in middle_check.anchors():
        anchor_proofs.write(work / f"anchor-stage-{k}.json", json.dumps(rows))


def main():
    print("IID upper bound", flush=True)
    rows = iid_barrier.run(16, 18, 37)
    assert len(rows) == 591
    iid_batches.generate(rows)
    print("IID exterior intervals", flush=True)
    common_check.generate()

    middle_inputs()
    # Keep existing files intact and report any differences on a second run.
    middle_batches.save = anchor_proofs.write
    middle_batches.generate([])
    assemble_receipts.iid_bounds()

    anchor_proofs.dest.mkdir(exist_ok=True)
    for name in anchor_proofs.names:
        print(f"IID anchor {name}", flush=True)
        # LeftPart00 is imported directly from MiddleChecks.
        for k in range(1 if name == "Left" else 0, 32):
            anchor_proofs.part(name, k)
        anchor_proofs.finish(name)

    cell_proofs.dest.mkdir(exist_ok=True)
    for j, i in enumerate(cell_proofs.targets, 1):
        name = f"Cell{i:03}"
        anchor_proofs.write(cell_proofs.dest / f"{name}.lean", cell_proofs.render(name))
        if j % 10 == 0 or j == len(cell_proofs.targets):
            print(f"IID cell proofs {j}/{len(cell_proofs.targets)}", flush=True)
    cell_proofs.finish()


if __name__ == "__main__":
    main()
