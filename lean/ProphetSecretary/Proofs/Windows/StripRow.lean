module

public import ProphetSecretary.Proofs.Windows.StripOmega
public import ProphetSecretary.Proofs.Windows.StripDiscount
public import ProphetSecretary.Proofs.Windows.StripIntegrals
public import ProphetSecretary.Proofs.Windows.StripPriceArea

/-! Interface of the row certificates, separating checks shared by a
profile from those specific to one probability interval. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip
open StripChord WeightsMesh StripDP

variable {p : Input} {r : Row}

def Input.full (p : Input) (r : Row) := Kernel.tables (p.test r)

structure MeshProof (p : Input) (r : Row) : Prop where
  range : p.rangeOK r = true
  nodes : p.nodesOK r = true
  cells : Span p.item 0 4000
  minima : Span (p.omegaItem r) 0 4000
  charge : p.chargeOK = true

theorem MeshProof.params (h : MeshProof p r) : Parameters (p.test r) r :=
  Input.params h.range h.nodes

theorem MeshProof.weights (h : MeshProof p r) :
    Checks (p.test r) (scaled p.weight) (scaled p.ratio) (scaled p.omega) :=
  Input.weight_test h.cells h.minima h.charge

theorem MeshProof.valid (h : MeshProof p r) : (p.full r).valid :=
  h.params.valid (p.shape r) h.weights

def RowCosts (p : Input) (r : Row) : Prop :=
  Controls (p.full r) false 0 ∧ ∃ d, Controls (p.full r) true d ∧
    Nonempty (Budget (p.full r) (scaled p.weight) (scaled p.ratio) d)

theorem MeshProof.done (h : MeshProof p r) {g : ℚ} {v : Exact.Vertices}
    {active : Bool} {lambda : ℤ} (hg : (g:ℝ) = reward r.base)
    (hv : Exact.Covers g v) (hp : p.d.check g v r.path = true)
    (hl : active = true → logTest r lambda = true)
    (he : ∀ i, p.d.early i = if active then Early.early (gInt r.base) lambda i else 0)
    (hd : Discount (p.full r)) (hc : RowCosts p r) :
    ∃ a : Test, Evidence r a := by
  obtain ⟨ho,d,hs,⟨b⟩⟩ := hc
  exact ⟨_,certify h.params (p.shape r) h.weights
    ⟨p.d,v,g,active,lambda,hg,hv,hp,p.grid r,hl,he,hd⟩ ho hs b⟩

end Sharp.Windows.Strip
