"""Read window inputs, run the C++ checks and encode integer columns for Lean."""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import subprocess as sp
from time import perf_counter

work = Path('.lake/window-work')
INPUTS = Path(__file__).resolve().parents[1] / 'inputs/secretary/windows'


def source(name):
    return (INPUTS / name).read_bytes().decode()


def write(path, data):
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
    assert path.read_text() == data


def compile_cpp(code, name, base):
    work.mkdir(parents=True, exist_ok=True)
    flags = ['-fsanitize=undefined','-fno-sanitize-recover=all'] if name.startswith('replay') else []
    digest = hashlib.sha256((code+' '.join(flags)).encode()).hexdigest()[:14]
    binary = work / f"{name}-{int(base)}-{digest}"
    if not binary.exists():
        sp.run(['g++', '-std=c++17', '-O3', '-UNDEBUG', *(['-DBASELINE'] if base else []),
                *flags, '-x', 'c++', '-', '-o', binary], input=code, text=True, check=True,
               env=dict(os.environ, TMPDIR=str(work.resolve())))
    return binary


def jobs():
    lines = iter(source('charges72.txt').splitlines())
    for count, rate in [(4,0),(1,917),(2,799),(1,598),(1,511),(2,431),(4,288)]:
        rows = [next(lines) for _ in range(count)]
        yield 'base', int(rows[0].split()[0]), rate*10**6, ['0', str(count), *rows]
    assert not list(lines)
    for name,q,rate in [('low',0,0), ('middle',400000000,917000000),
                        ('high',450000000,799000000),('next',472250000,751000000),
                        ('last',510000000,674000000)]:
        lines = iter(source(name+'.txt').splitlines())
        for _ in range(int(next(lines))):
            a, b = next(lines), next(lines)
            yield name, q, rate, [a, b, *[next(lines) for _ in range(int(b))]]
        assert not list(lines)


def change(code, old, new):
    assert code.count(old) == 1, old
    return code.replace(old, new)


def instrument(code):
    code = change(code, 'struct KGrid{', 'Z full=0,skip=0,visits[2]={},maxV[2]={};\nstruct KGrid{')
    code = change(code, 't=2*S;return;', 'skip++;t=2*S;return;')
    code = change(code, 'auto &q=mom[v];', 'full++;auto &q=mom[v];')
    code = change(code, 'int id=i*N+j-1;\n    Z v=', 'visits[special]++;int id=i*N+j-1;\n    Z v=')
    code = change(code, 'assert(path.solve(false)<=0);', 'Z ordinary=path.solve(false);')
    code = change(code, '<<(ub<=S?" pass":" FAIL")', '<<" "<<ordinary<<" "<<full<<" "<<skip<<" "<<visits[0]<<" "<<visits[1]')
    return code


def run(code, label, keys=None, workers=8, receipt=False):
    variants = list(jobs())
    todo = list(range(len(variants))) if keys is None else list(keys)
    checks = {}
    for line in source('receipt.txt').splitlines():
        if line.endswith(' pass'):
            checks.setdefault(line.split()[0], []).append(list(map(int,line.split()[2:-1])))
    expected = []
    for name,q,rate,rows in variants:
        expected.append([checks[name].pop(0) for _ in range(int(rows[1]))])
    binaries = {}
    for base in sorted({variants[i][0]=='base' for i in todo}):
        binaries[base] = compile_cpp(code, label, base)
        u = work / f'U{int(base)}'
        if not u.exists():
            if base:
                write(u, sp.check_output([compile_cpp(source('initial.cpp'),'initial',True)], text=True))
            else:
                write(u, source('initial.txt'))
    def check(i):
        name,q,rate,rows = variants[i]
        base = name=='base'
        data = work / f'profile{i}'
        write(data, '1\n'+'\n'.join(rows)+'\n')
        p = sp.run([binaries[base], work/f'U{int(base)}', data, str(q), str(rate)],
                   capture_output=True, text=True)
        if p.returncode not in (0,1):
            raise ValueError((i, p.stderr))
        fields = [list(map(int,row.split()[1:])) for row in p.stdout.splitlines()]
        assert len(fields)==int(rows[1])
        if receipt:
            assert [r[:7] for r in fields] == expected[i], i
            assert all(r[7]<=0 for r in fields)
        return i, fields
    start = perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        out = dict(pool.map(check, todo))
    print(label,len(out),'profiles',sum(map(len,out.values())),'tests',workers,'workers',
          round(perf_counter()-start,2),'seconds excluding compilation and initial')
    results = ''.join(' '.join(map(str,[i,*row]))+'\n' for i,rs in out.items() for row in rs)
    write(work / (label+'-'+hashlib.sha256(results.encode()).hexdigest()[:10]+'.txt'), results)
    return out


if __name__ == '__main__':
    args = argparse.ArgumentParser()
    args.add_argument('ids', type=int, nargs='*')
    args.add_argument('-j', type=int, default=8)
    a = args.parse_args()
    res = run(instrument(source('verify.cpp')), 'original', a.ids or None, a.j, True)
    full,skip,ordinary,special = (sum(rows[-1][idx] for rows in res.values()) for idx in range(8,12))
    print('full triples',full,'guard skips',skip,'fraction of rectangular grid',full/(4e6*len(res)))
    print('visited DP cells',ordinary,special)
    print('smallest ordinary slack among nonpositive solutions',min(-r[7] for rs in res.values() for r in rs))


def nat_vector(values, bits=None):
    """Return Lean source for a function ℕ → ℕ, zero past the last entry."""
    if bits is None:
        bits = max(1, max(values, default=0).bit_length())
    if bits < 1 or any(not 0 <= v < (1 << bits) for v in values):
        raise ValueError("Entries must be nonnegative and fit the given width")
    # Keep each literal below about 8192 bits to limit parsing time.
    stride = max(1, 8192//bits)
    width = stride*bits
    parts = [sum(x << (j*bits) for j,x in enumerate(values[k:k+stride]))
             for k in range(0,len(values),stride)]

    def combine(a,b):
        if a == b:
            return "0"
        if b == a+1:
            return f"0x{parts[a]:x}"
        m = (a+b)//2
        return f"(Nat.add {combine(a,m)} (Nat.shiftLeft {combine(m,b)} {(m-a)*width}))"

    packed = combine(0,len(parts))
    return f"(fun i => Nat.mod (Nat.shiftRight {packed} (Nat.mul i {bits})) {1 << bits})"
