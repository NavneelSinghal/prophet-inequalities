module

public import ProphetSecretary.Proofs.Fixed.CertRootData
public import ProphetSecretary.Proofs.Fixed.CertDuration
public import ProphetSecretary.Proofs.Fixed.CertCost

/-! Soundness of the reference-mark test on a rate and threshold box. -/

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle

def rootOK (d : Box) (w : Root) : Bool :=
  decide (0 ≤ d.z.lo ∧ 0 ≤ d.z.hi ∧ 0 ≤ d.q) &&
  (Q.exact (-d.l.hi)).expOK && (Q.exact (-d.l.lo)).expOK &&
  above d.l.hi d.a.hi d.z.lo w.rl w.hl &&
  below d.l.lo d.a.lo d.z.hi w.ru w.hu &&
  decide (0 < (cost d.q d.a.lo w.rl w.hl).lo ∧ (cost d.qUpper d.a.hi w.ru w.hu).hi < 0)

theorem root {d : Box} {w : Root} {l a z : ℝ} (hd : d.ok = true)
    (hw : rootOK d w = true) (hl : d.l.Holds l) (ha : d.a.Holds a)
    (hr : centralRange l a) (hz : reference l a z) : d.z.Holds z := by
  simp only [rootOK,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨hlo,hhi,hq⟩,hex⟩,hex'⟩,hab⟩,hbe⟩,hpos,hneg⟩ := hw
  refine root_of_cost (w := w) hd hlo hhi hq hex hex' (above_sound hab)
    (below_sound hbe) ?_ ?_ hl ha hr hz
  · exact lt_of_lt_of_le (Q.val_zero.symm.trans_lt (Q.val_lt.mpr hpos))
      (cost_sound d.q d.a.lo w.rl w.hl).1
  · exact lt_of_le_of_lt (cost_sound d.qUpper d.a.hi w.ru w.hu).2
      ((Q.val_lt.mpr hneg).trans_eq Q.val_zero)

end Sharp.Fixed.Cert
