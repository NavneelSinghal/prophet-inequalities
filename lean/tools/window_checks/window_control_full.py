"""Assemble the first window row from its two recurrence and price proofs."""
import re
from window_checks.window_control_row import row000 as source
from window_checks.window_control_weights import row000
from window_work import write,work

def coverage(tag,section):
    labels=re.findall(r'^def (band\d+) : Band :=',section,re.M)
    assert labels==[f'band{i}' for i in range(len(labels))] and labels
    tests='\n'.join(f'theorem grid{i} : band{i}.gridOK band{i}.n = true := by decide +kernel'
                    for i in range(len(labels)))
    chain='rfl'
    for i in reversed(range(len(labels))):
        chain=f'Bool.and_eq_true_iff.mpr ⟨grid{i},\n    {chain}⟩'
    return f"""
namespace {tag}
{tests}
theorem grids : ∀ b ∈ bands, b.gridOK b.n = true := by
  apply List.all_eq_true.mp
  exact {chain}
end {tag}
"""

def module():
    f=work/'control-cost-row000-links.lean'
    src=f.read_text() if f.exists() else source(True)
    text=row000(src,True).replace('public import ProphetSecretary.Proofs.Windows.StripNatWeights',
        'public import ProphetSecretary.Proofs.Windows.StripNatFinish\npublic import ProphetSecretary.Proofs.Windows.DiscountChecks.Join000')
    ns='Sharp.Windows.StripDP.NatControl.Row000'
    text=text.split('end '+ns)[0]
    for tag in ('Ordinary','Distinguished'):
        sec=src.split('namespace '+tag+'\n')[1].split('end '+tag)[0]
        text+=coverage(tag,sec)
    return text+"""
theorem evidence
    (ho : Prices (input000.full Strip.Saved.row000) false Ordinary.bands)
    (hd : Prices (input000.full Strip.Saved.row000) true Distinguished.bands) :
    ∃ a : Test, Strip.Evidence Strip.Saved.row000 a := by
  have o := Ordinary.linked.controls (a:=input000.full Strip.Saved.row000)
    rfl rfl Ordinary.weights Ordinary.grids ho
  have d := Distinguished.linked.controls (a:=input000.full Strip.Saved.row000)
    rfl rfl Distinguished.weights Distinguished.grids hd
  apply Strip.DiscountChecks.row000
  · simpa only [Int.cast_zero,zero_div] using o
  · simpa only [StripChord.S,Int.cast_pow,Int.cast_ofNat] using d

#print axioms evidence
end Sharp.Windows.StripDP.NatControl.Row000
"""
