"""Generate the two lists of control inequalities for a window test."""
from itertools import accumulate

from window_checks.window_budget import block_weights, candidates, fee
from window_checks.window_control_cost import NAMES, records, preflight
from window_work import nat_vector
from window_checks.window_weights import M, charges, weights, up
from window_work import work, write


def blocks(rows):
    groups = []
    for row in rows:
        if row[4] == 1:
            groups.append([])
        group = groups[-1]
        assert row[4] == len(group)+1
        assert not group or group[0][:4] == row[:4]
        group.append(row)
    return groups


def validate(groups, bound, rid=0, suffix=False):
    pid,lo,hi,step,*_ = candidates[rid]
    B = list(accumulate(block_weights(pid,lo,hi,step),initial=0))
    e = M
    top = factor = cap = 0
    last = {}
    for group in groups:
        s,l,h,b = group[0][:4]
        assert 0 < s <= e and (l,h,b) == (B[e-s],B[e],B[e-1])
        assert (h-l)%s == 0 and all(B[k+1]-B[k]==(h-l)//s for k in range(e-s,e))
        for r in group:
            x = r[5]
            expected = last[x] if x<=cap else (top-(x-cap)*h*factor,factor)
            assert r[9:11]==expected
        last = {r[5]:r[7:9] for r in group}
        cap = group[-1][5]
        top,factor = last[cap]
        e -= s
    assert 0<=e<M and (e==0 or suffix and e*10**9<=M*lo)
    lastValue=top-(2000-cap)*B[e]*factor
    value = up(lastValue,2000*(1<<43)*M)
    assert suffix or value <= bound
    print(len(groups),"blocks",sum(map(len,groups)),"controls, result",value,"allowed",bound)
    return e,bound*2000*(1<<43)*M-lastValue


def section(kind,rows,bound,links=False,rid=0,suffix=False):
    groups = blocks(rows)
    k,cost=validate(groups,bound,rid,suffix)
    src = [f"namespace {kind}"]
    names = []
    idx = 0
    while idx < len(groups):
        end = idx
        batch = []
        while end<len(groups) and len(batch)+len(groups[end])<=1536:
            batch.extend(groups[end])
            end += 1
        assert end>idx
        cols = dict(zip(NAMES,zip(*preflight(batch)),strict=True))
        for field in NAMES[5:]:
            src.append(f"def {field}{idx} := {nat_vector(cols[field])}")
        def fields(start,end):
            return ",".join(f"{key}{idx} i" for key in NAMES[start:end])
        src.append(f"""def table{idx} : Data :=
  ⟨x{idx},right{idx},fun i => ⟨{fields(7,12)}⟩,fun i => ⟨{fields(12,16)}⟩⟩""")
        offset = 0
        for j in range(idx,end):
            s,l,h,b = groups[j][0][:4]
            n = len(groups[j])
            src.append(f"def band{j} : Band := ⟨{s},{l},{h},{b},{n},{offset},table{idx}⟩")
            src.append(f"theorem ok{j} : band{j}.ok = true := by decide +kernel")
            names.append(f"band{j}")
            offset += n
        idx = end
    src.append(f"def bands := [{','.join(names)}]")
    proof = "NatControl.nil"
    for j in reversed(range(len(names))):
        proof = f"NatControl.cons ok{j} ({proof})"
    src.append(f"theorem valid : NatControl.Valid bands :=\n  {proof}")
    if links:
        steps = []
        time = M
        for j,group in enumerate(groups):
            later = f"(some band{j-1})" if j else "none"
            src.append(f"theorem link{j} : band{j}.linkOK {later} = true := by decide +kernel")
            steps.append(f"NatControl.advance (e:={time}) ok{j} link{j} (by decide) (")
            time -= group[0][0]
        assert time == k
        if suffix:
            src.append(f"def cost : ℤ := {cost}")
            src.append(f"theorem initial : Suffix.initialOK {names[-1]} cost ({bound}) = true := by decide +kernel")
            chain = "\n  ".join(steps).replace("NatControl.advance","Suffix.advance") + "Suffix.start" + ")"*len(groups)
            src.append(f"theorem linked : Suffix {k} {names[-1]} 4000 none bands :=\n  {chain}")
        else:
            src.append(f"theorem initial : {names[-1]}.initialOK ({bound}) = true := by decide +kernel")
            chain = "\n  ".join(steps) + "NatControl.done initial" + ")"*len(groups)
            src.append(f"theorem linked : NatControl.Run ({bound}) 4000 none bands :=\n  {chain}")
    src.append(f"end {kind}")
    return "\n".join(src)


def row000(links=False):
    w = weights(0)
    bound = 999598300-w.base-w.prefix-fee(charges(0)[0][2:],candidates[0][8])
    ordinary,distinguished,*_ = list(records(0))
    assert [len(ordinary[2]),len(distinguished[2])] == candidates[0][6:8]
    header = """module
public import ProphetSecretary.Proofs.Windows.StripNatControlBatch

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace Sharp.Windows.StripDP.NatControl.Row000
"""
    if links:
        header = header.replace("StripNatControlBatch","StripNatControlLink")
    return header + section("Ordinary",ordinary[2],0,links) + "\n" + section("Distinguished",distinguished[2],bound,links) + """
end Sharp.Windows.StripDP.NatControl.Row000
"""
