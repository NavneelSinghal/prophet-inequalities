"""Run the three numerical verifications in fresh Python processes."""

import argparse
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=1,
                        help='number of processes for the rectangle check')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    if sys.version_info < (3, 9):
        raise SystemExit('Use Python 3.9 or later.')
    if not __debug__:
        raise SystemExit('Run without -O.')
    folder = Path(__file__).resolve().parent
    for script, extra in [('root.py', []), ('small.py', []),
                          ('large.py', [str(args.workers)])]:
        subprocess.run([sys.executable, '-I', '-B', str(folder / script), *extra],
                       check=True)
    print('PASS  all three numerical checks')


if __name__ == '__main__':
    main()
