"""Prove the price, debit and forced-prefix inequalities for both runs.
The serial indices are hints, all references checked by StripKernelLedger.
"""
from window_checks.window_kernel_table import rectangles,output,common_source,vector,joined,pack,ROOT,ROWS
from window_checks.window_control_row import blocks,records
from window_checks.window_control_prefix import prefix_lines,attachment
from window_checks.window_quote import tables
from window_checks.window_bill_preflight import slack
from window_work import jobs

def dense(vals):
    return vector(vals,max(1,max(vals).bit_length()),128)

def price_lookup(pairs):
    def word(v):
        return pack([v.low,v.q0+(1<<51),v.z0+(1<<51),v.feeL,
                      v.q1+(1<<51),v.z1+(1<<51),v.feeR],52)
    return f"""
def priceData := {vector([word(v) for v in pairs],364,32)}
def pair (i : ℕ) : Strip.PricePair :=
  let w := priceData i
  let col := fun j => Nat.land (Nat.shiftRight w j) 4503599627370495
  let signed := fun j => (Int.ofNat (col j) - 2251799813685248)
  ⟨col 0,⟨signed 52,signed 104,col 156⟩,⟨signed 208,signed 260,col 312⟩⟩
"""

def row(pid,rid,cells,refs,runs,lines,block=64):
    suffix=f'{rid:03}'
    lookup={}
    pairs=[]
    tab=tables(rid)
    def quote(k):
        if k not in lookup:
            lookup[k]=len(lookup)
            pairs.append(tab.pair(*cells[k][:4]))
        return lookup[k]
    prefix=[]
    proofs=[]
    for mode,name in [(False,'Ordinary'),(True,'Distinguished')]:
        cols=[]
        times=[0]*4001
        e=4000
        bands=[]
        path=refs[rid,mode]
        for group in blocks(runs[int(mode)]):
            a=e-group[0][0]
            times[a]=len(cols)
            idx=[0]*len(group)
            j=len(group)-1
            while j>=0:
                x,right=group[j][5:7]
                assert x%2==0 and right in (0,1)
                k=path[a,x//2]
                z=cells[k]
                assert z[:2]==[a,e] and x==2*z[3]
                idx[j]=quote(k)
                for c in ([0,1,2] if right else [2]):
                    assert all(v>=0 for _,v in slack(z,group[j+c-2],pairs[idx[j]],c)),(rid,a,j,c)
                j-=1+right
            cols.extend(idx)
            bands.append((a,e))
            e=a
        if mode:
            assert sum(x[0] for x in lines)==e
            if rid:
                first=e
                force=[0]*(first+1)
                star=list(jobs())[pid][1]*4000//10**9
                for length,x,y in lines:
                    a=e-length
                    if e>star:
                        k=path[a,1000]
                        z=cells[k]
                        assert z[:2]==[a,e] and z[3]==1000
                        force[e]=quote(k)
                    e=a
                prefix.append(attachment(rid,first,lines))
                prefix.append(f"""
def forceIdx := {dense(force)}
theorem linesOK : ledger.forced data input{suffix} book forceIdx {first} prefixLines = true :=
  by decide +kernel
theorem prefixBound : PrefixFees (input{suffix}.full Strip.Saved.row{suffix}) {first} prefixLines :=
  hv.prefixFees linesOK
""")
        else:assert e==0
        proof=f"""
namespace {name}Test
open {name}
def starts := {dense(times)}
def positions := {dense(cols)}
def idx (a k : ℕ) := positions (Nat.add (starts a) (Nat.sub k 1))
def test := ledger.bill data idx
"""
        for j,(a,e) in enumerate(bands):
            proof+=f"theorem grid{j} : feeGridOK (test {a} band{j}) band{j} band{j}.n = true := by decide +kernel\n"
        chain='rfl'
        for j in reversed(range(len(bands))):
            a,e=bands[j]
            chain=f'Ledger.block (e:={e}) (b:=band{j}) grid{j} (\n    {chain})'
        proof+=f'theorem allOK : feeRunOK test 4000 bands = true :=\n    {chain}\n'
        if rid==0:
            proof+=f'theorem capped : NatControl.caps Strip.Saved.row000 {str(mode).lower()} 4000 bands = true := by decide +kernel\n'
        proof+=f"""
theorem fees : Fees (input{suffix}.full Strip.Saved.row{suffix}) {str(mode).lower()} bands :=
  hv.fees grids capped allOK
end {name}Test
"""
        proofs.append(proof)
    ns='Sharp.Windows.StripDP.Poly.FeeChecks.Row'+suffix
    dep=f'KernelChecks.K{pid:03}'
    out=f"""module
public import ProphetSecretary.Proofs.Windows.StripKernelLedger
public import ProphetSecretary.Proofs.Windows.{dep}
public import ProphetSecretary.Proofs.Windows.QuoteChecks.Q{suffix}
public import ProphetSecretary.Proofs.Windows.ControlChecks.Row{suffix}

@[expose] public section
noncomputable section
namespace {ns}
open NatControl NatControl.Row{suffix} PackedMoment
open Strip.BudgetChecks.B{pid:03} Strip.QuoteChecks.Q{suffix} Poly.{dep}
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
{price_lookup(pairs)}
def ledger : Ledger := ⟨{len(pairs)},{dense(list(lookup))},pair⟩
def testPrice := ledger.check data input{suffix} book
"""
    names=[]
    for i in range(0,len(pairs),block):
        part=f'p{i:06}'
        names.append(part)
        out+=f'theorem {part} : Strip.Span testPrice {i} {min(len(pairs),i+block)} := Strip.Span.prove (by decide +kernel)\n'
    out+=f"""
theorem checked : Strip.Span testPrice 0 ledger.n :=
  {joined(names).replace("Span.join","Strip.Span.join")}
theorem hv : ledger.Valid data input{suffix} Strip.Saved.row{suffix} book :=
  ⟨Strip.BudgetChecks.B{pid:03}.valid{suffix},book_valid,Poly.{dep}.valid{suffix},checked⟩
"""
    out+='\n'.join(proofs+prefix)
    if rid:
        end='of_fees OrdinaryTest.fees DistinguishedTest.fees (prefixCost prefixBound)'
    else:
        end="""NatControl.Row000.evidence
    (prices_of_fees OrdinaryTest.capped OrdinaryTest.fees)
    (prices_of_fees DistinguishedTest.capped DistinguishedTest.fees)"""
    return out+f"""
theorem evidence : ∃ a : Test, Strip.Evidence Strip.Saved.row{suffix} a :=
  {end}
#print axioms {ns}.evidence
end {ns}
"""

def generate(pid,ids=None,kernel=False):
    cells,prev,refs=rectangles(pid)
    if kernel:
        from window_checks.window_kernel_table import mesh_source,source
        if ids and ROWS.index(pid) not in ids:raise ValueError("first price table required")
        output(f'KernelMeshChecks/M{pid:03}.lean',mesh_source(pid))
        output(f'KernelChecks/K{pid:03}.lean',source(pid,cells,prev))
    lines=prefix_lines(pid)
    branches=iter(records(pid))
    for k,c in enumerate(ROWS):
        if c!=pid:continue
        runs=[]
        for name in ('ordinary','distinguished'):
            _,tag,data=next(branches)
            assert name==tag
            runs.append(data)
        if ids and k not in ids:continue
        output(f'QuoteChecks/Q{k:03}.lean',common_source(k))
        output(f'FeeChecks/Row{k:03}.lean',row(pid,k,cells,refs,runs,lines[k]))
    assert not list(branches)
