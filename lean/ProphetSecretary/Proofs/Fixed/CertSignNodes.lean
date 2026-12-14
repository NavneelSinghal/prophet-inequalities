module

public import ProphetSecretary.Proofs.Fixed.CertSignProve

@[expose] public section

/- Match the proved formulas to the original predicates. The low check
uses the loss already stored in the packed word for the pass over bins. -/
namespace Sharp.Fixed.Cert.SignGraph
open NodeInputs

abbrev High := Box → Node → Fast.Row → Bool
abbrev Low := Box → Node → ℤ → ℤ → ℤ → ℤ → Bool

def highTest (test : High) (d : Box) (p : Input) :=
  test d p.node (NatBins.row p.word)

def lowTest (test : Low) (d : Box) (p : Input) :=
  test d p.node (Direct.NatLoss.fieldAt p.word 0) (Direct.NatLoss.fieldAt p.word 144)
    (Direct.NatLoss.fieldAt p.word 288) (Direct.NatLoss.fieldAt p.word 432)

theorem highSound {test : High} (ok : ∀ d n r, test d n r = true → high d n r)
    {d : Box} {ps : List Input} (h : ps.all (highTest test d) = true) :
    ∀ p ∈ ps, ready d p := fun p hp => ok d p.node (NatBins.row p.word) (List.all_eq_true.mp h p hp)

theorem lowSound {test : Low} (ok : ∀ d n x p t f, test d n x p t f = true → low d n x p t f)
    {d : Box} {ps : List Input} (h : ps.all (lowTest test d) = true) :
    ∀ p ∈ ps, directReady d p := by
  intro p hp
  have v := List.all_eq_true.mp h p hp
  unfold lowTest at v
  obtain ⟨he,hx,hr,ht,hf,ho,hq⟩ := ok _ _ _ _ _ _ v
  exact ⟨he,hx,hr,ht,hf,rfl,ho,hq⟩

end Sharp.Fixed.Cert.SignGraph
