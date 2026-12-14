"""Regenerate the counted free-order and price inequalities without invoking Lean."""
from pathlib import Path
import sys
import argparse

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))


def free_order():
    import fo_batches as fo
    from fo_join import contents
    lines = fo.rows()
    fo.OUT.mkdir(exist_ok=True, parents=True)
    for k, ids in enumerate(fo.groups(lines), 1):
        certificates = [(i, fo.certificate(lines[i-1])) for i in ids]
        fo.write_once(fo.OUT / f'Bounds{k:03}.lean', fo.group_text(certificates))
        fo.write_once(fo.OUT / f'Other{k:03}.lean', fo.other_text(k, lines, ids))
    fo.write_once(fo.OUT.parent / 'LargeData.lean', contents(lines))
    print('Free order:', k, 'groups', flush=True)


def prices():
    import price_batches as pr
    tree = pr.Tree(pr.read_trace())
    names = pr.generate_modules(tree, list(pr.plan(tree)))
    print('Prices:', len(names), 'groups', flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('part', choices=['free-order', 'prices', 'both'], nargs='?', default='both')
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O')
    if args.part != 'free-order':
        prices()
    if args.part != 'prices':
        free_order()
