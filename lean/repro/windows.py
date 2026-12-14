"""Generate the window certificates from lean/inputs/secretary/windows/. Run from lean/.

The optional --profiles argument selects profiles for source generation.
The integer calculation always checks all 196 tests before emitting proofs."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from window_checks.window_control_cost import LEDGER
from window_checks.window_control_full import module as control_zero
from window_checks.window_control_rows import emit as control_row, records
from window_dp_preflight import main as preflight
from window_checks.window_fee_proofs import generate as fees
from window_final_join import TARGET, generate as join
from window_initial import polygon
from window_checks.window_log_knots import generate as logs
from window_checks.window_moment_profile import generate as moments
from window_checks.window_packed_row import combined, mesh, profile
from window_checks.window_quote import ROOT, ROWS
from window_checks.window_rounds import generate as rounds
from window_checks.window_row_replay import emit as separate_checks
from window_work import work, write


def prepare(workers):
    work.mkdir(parents=True, exist_ok=True)
    for i, name in enumerate(("sharp", "base")):
        upper, witness = polygon(name, rounds=6)
        write(work / f"U{i}r6", " ".join(map(str, upper)))
        rounds({name: witness}, name, False)
    logs()
    # Also prepares the two original initial tables U0 and U1, and profile0
    # through profile149, using the supplied verifier.
    preflight(argparse.Namespace(ids=[], j=workers))
    digest = sha256(LEDGER.read_bytes()).hexdigest()[:12]
    if LEDGER.name != f"window-dp-counts-{digest}.json":
        raise ValueError(f"Unexpected integer counts in {LEDGER}")
    for folder in ("ProfileChecks", "MeshChecks", "PackedChecks", "MomentChecks", "ControlChecks"):
        (ROOT / folder).mkdir(exist_ok=True)


def generate(pid):
    # Quote and kernel generators read the unpacked P and M files, even for
    # profiles whose Lean proofs import only the combined version.
    if pid < 4:
        separate_checks(pid)
    else:
        write(profile.root / f"P{pid:03}.lean", profile.generate(pid))
        write(mesh.root / f"M{pid:03}.lean", mesh.generate(pid))
        # Match the production choices in tools/window_packed_row.py.
        write(ROOT / f"PackedChecks/Profile{pid:03}.lean",
              combined(pid, reuse=pid not in (4, 101)))

    ids = [row for row, owner in enumerate(ROWS) if owner == pid]
    data = list(records(pid))
    assert len(data) == 2 * len(ids)
    for index, row in enumerate(ids):
        src = (control_zero() if row == 0 else
               control_row(pid, index, row, data[2 * index:2 * index + 2]))
        write(ROOT / f"ControlChecks/Row{row:03}.lean", src)
    write(ROOT / f"MomentChecks/Profile{pid:03}.lean", moments(pid))
    fees(pid, kernel=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--profiles", type=int, nargs="+")
    args = parser.parse_args()
    if not __debug__ or args.workers < 1:
        parser.error("Enable assertions and specify a positive worker count")
    ids = sorted(set(args.profiles) if args.profiles else set(ROWS))
    if not set(ids) <= set(ROWS):
        parser.error("Profile IDs must be between 0 and 149")
    assert set(ROWS) == set(range(150)) and len(ROWS) == 196
    prepare(args.workers)
    if args.workers == 1:
        for pid in ids:
            generate(pid)
    else:
        # Helpers compile separate binaries for the baseline and sharp
        # variants on first use. Finish one of each before sharing binaries.
        first = {}
        for pid in ids:
            first.setdefault(profile.profiles()[pid][0] == "base", pid)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            list(pool.map(generate, first.values()))
            list(pool.map(generate, sorted(set(ids) - set(first.values()))))
    if set(ids) == set(ROWS):
        write(TARGET, join())
        print(TARGET)


if __name__ == "__main__":
    main()
