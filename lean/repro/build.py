"""Check the distributed inputs, generate the remaining Lean sources or verify the proofs. Run from lean/."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
GROUPS = ('fo_prices', 'iid', 'fixed', 'windows')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    h = sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def manifest(path):
    files = {}
    for line in Path(path).read_text().splitlines():
        h, name = line.split('  ', 1)
        p = Path(name)
        if p in files or p.is_absolute() or '..' in p.parts or not re.fullmatch('[a-f0-9]{64}', h):
            raise ValueError(f'Invalid manifest entry for {p}')
        files[p] = h
    if not files:
        raise ValueError(f'Empty manifest {path}')
    return files


def check(files, root=Path('.')):
    missing, wrong = [], []
    total = 0
    for p, h in files.items():
        src = root / p
        if not src.is_file():
            missing.append(p)
        elif digest(src) != h:
            wrong.append(p)
        else:
            total += src.stat().st_size
    if missing or wrong:
        raise ValueError(f'{len(missing)} missing, {len(wrong)} different. '
                         f'First few: {", ".join(map(str, (missing + wrong)[:5]))}')
    print(f'Matched {len(files):,} files ({total:,} bytes)', flush=True)


def check_inventory():
    required = manifest('repro/lean.sha256')
    auxiliary = manifest('repro/auxiliary.sha256')
    if required.keys() & auxiliary.keys():
        raise ValueError('Overlapping module manifests')
    found = set(Path('.').glob('*.lean'))
    for folder in ('ProphetSecretary', 'tools', 'repro', 'inputs'):
        found.update(Path(folder).rglob('*.lean'))
    extra = found - required.keys() - auxiliary.keys() - {Path('tools/CheckStatements.lean')}
    if extra:
        raise ValueError(f'Unexpected Lean source: {min(extra)}')
    return required, auxiliary


def run(*cmd, **kwargs):
    print('Running', *cmd, flush=True)
    t = time.monotonic()
    p = sp.run(cmd, check=True, **kwargs)
    print(f'Completed in {time.monotonic() - t:.1f} seconds', flush=True)
    return p


def check_axioms(output):
    expected = json.loads(Path('comparator.json').read_text())['theorem_names']
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", output, re.M)
    if len(set(expected)) != 80 or sorted(expected) != sorted(name for name, _ in reports):
        raise ValueError('The axiom reports do not cover the 80 targets exactly once')
    for name, deps in reports:
        extra = {ax.strip() for ax in deps.split(',') if ax.strip()} - ALLOWED
        if extra:
            raise ValueError(f'{name} uses {sorted(extra)}')
    print('All 80 proofs use only permitted axioms.')


def verify(lake, workers):
    env = dict(os.environ, LEAN_NUM_THREADS=str(workers))
    run(lake, 'build', '+ProphetSecretary', '+ProphetSecretary.Challenge', env=env)
    run(lake, 'env', 'lean', '-j1', 'tools/CheckStatements.lean', env=env)
    query = sp.check_output([sys.executable, '-B', 'tools/audit_statements.py', '--axioms'])
    out = run(lake, 'env', 'lean', '-j1', '--stdin', input=query, stdout=sp.PIPE, env=env)
    check_axioms(out.stdout.decode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['inputs', 'generate', 'check', 'verify', 'all'])
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    if not __debug__ or args.workers < 1:
        parser.error('Use a positive worker count and enable Python assertions.')
    os.chdir(ROOT)
    if not Path('repro/inputs.sha256').is_file():
        parser.error('Run in an extracted release.')
    check(manifest('repro/inputs.sha256'))
    check(manifest('STATEMENTS.sha256'))
    run(sys.executable, '-B', 'tools/audit_statements.py')
    required, auxiliary = check_inventory()
    if args.action == 'inputs':
        return
    if args.action in ('generate', 'all'):
        for group in GROUPS:
            flags = ['--workers', str(args.workers)] if group == 'windows' else []
            run(sys.executable, '-B', f'repro/{group}.py', *flags)
    if args.action in ('generate', 'all'):
        check_inventory()
    check(required)
    check(auxiliary)
    if args.action in ('verify', 'all'):
        verify(args.lake, args.workers)


if __name__ == '__main__':
    main()
