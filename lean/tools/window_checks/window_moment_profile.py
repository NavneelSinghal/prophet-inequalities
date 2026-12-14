"""Assemble one moment proof for all tests that use the same clock profile."""
from pathlib import Path
from window_checks.window_moment_cost import sample, pack, verify
from window_work import jobs, write

ROOT = Path('ProphetSecretary/Proofs/Windows/MomentChecks')
PROFILES = list(jobs())
assert len(PROFILES) == 150 and sum(int(row[3][1]) for row in PROFILES) == 196


def vector(values, bits, stride):
    chunks = [pack(values[i:i+stride],bits) for i in range(0,len(values),stride)]
    def tree(lo, hi):
        if hi-lo == 1:
            return f'(fun _ => 0x{chunks[lo]:x})'
        mid = (lo+hi)//2
        return f'(Receipt.branch {mid}\n    {tree(lo,mid)}\n    {tree(mid,hi)})'
    return f'Receipt.lookup {bits} {stride} {tree(0,len(chunks))}'


def joined(names):
    if len(names) == 1:
        return names[0]
    mid = len(names)//2
    return f'(Span.join {joined(names[:mid])} {joined(names[mid:])})'


def generate(pid, block=80, size=4000):
    first = sum(int(row[3][1]) for row in PROFILES[:pid])
    count = int(PROFILES[pid][3][1])
    rows = sample(pid)[:size+1]
    heights = [0]
    for i, row in enumerate(rows[1:]):
        assert row[0] == rows[i][1]
        verify(row, rows[i][4])
        heights.append(row[3] - heights[-1])
    dep = f'BudgetChecks.B{pid:03}' if pid < 4 else f'PackedChecks.Profile{pid:03}'
    ns = f'Sharp.Windows.Strip.MomentChecks.Profile{pid:03}'
    src = [f"""module

public import ProphetSecretary.Proofs.Windows.StripMomentFast
public import ProphetSecretary.Proofs.Windows.{dep}

@[expose] public section
noncomputable section
namespace {ns}
open StripDP StripDP.PackedMoment BudgetChecks.B{pid:03}
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def s : Receipt where
  P := {vector([row[1] for row in rows],48,128)}
  D := {vector(heights,48,128)}
  z := {vector([row[4] for row in rows],2400,4)}
  q := {vector([row[5] for row in rows],2000,4)}

theorem header : s.header = true := by decide +kernel

def item := Fast.check s input{first:03}
"""]
    parts = []
    for i in range(0,size,block):
        name = f'cells{i:04}'
        parts.append(name)
        src.append(f'theorem {name} : Span item {i} {min(size,i+block)} := Span.prove (by decide +kernel)')
    src.append(f'\ntheorem checked{first:03} : Span (s.check input{first:03}) 0 {size} :=\n  Fast.sound {joined(parts)}')
    for rid in range(first+1,first+count):
        src.append(f'\ntheorem checked{rid:03} : Span (s.check input{rid:03}) 0 {size} :=\n'
                   f'  Receipt.reuse (p := input{first:03}) rfl checked{first:03}')
    src.append(f'\nend {ns}\n')
    return '\n'.join(src)
