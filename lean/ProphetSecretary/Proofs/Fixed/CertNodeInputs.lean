module

public import ProphetSecretary.Proofs.Fixed.CertNatLeaf
public import ProphetSecretary.Proofs.Fixed.DirectNatLossBins

/-! The two fixed-offer verifiers use the same ten mark fields but different
payoff formulas. Carry the original node together with its packed row and
derive both the arithmetic checks and their alignment from one list. -/

@[expose] public section
namespace Sharp.Fixed.Cert.NodeInputs

structure Input where
  node : Node
  word : ℕ

def exactValues (d : Box) (n : Node) : Values :=
  let v := prepare d n
  ⟨v.prof,v.neg,v.late,v.C⟩

def ready (d : Box) (p : Input) : Prop :=
  nodeOK d p.node = true ∧
  Fast.rowOK d p.node (exactValues d p.node) (NatBins.row p.word) = true

private theorem identity_values (d : Box) (ns : List Node) :
    prepared d ns (ns.map (exactValues d)) = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons,prepared,ih]
    simp [Values.matchesNode,exactValues,sameQ]

theorem segment {d : Box} {ps : List Input} {es : List NatBins.Entry}
    {x y left right : ℕ} (valid : es.all (NatBins.valid d) = true)
    (checks : ∀ p ∈ ps, ready d p)
    (edges : NatBins.edges y x (ps.map Input.word) = true)
    (run : NatBins.runAll es (ps.map Input.word) left right = true) :
    NatBins.Segment d es (ps.map Input.node) x y left right := by
  have hn : (ps.map Input.node).all (nodeOK d) = true := by
    apply List.all_eq_true.mpr
    intro n h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact (checks p hp).1
  refine NatBins.segment valid hn (identity_values _ _) ?_ edges run
  clear edges run hn
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,Fast.rowsOK]
    exact Bool.and_eq_true_iff.mpr ⟨(checks p (List.mem_cons_self ..)).2,
      ih (fun q hq => checks q (List.mem_cons_of_mem _ hq))⟩

def entry (p : Input) : Direct.Entry :=
  ⟨p.node,Direct.NatLoss.fieldAt p.word 576⟩

def grid (ps : List Input) (width : ℤ) : Direct.Grid :=
  ⟨(ps.map entry).toArray,width⟩

def directReady (d : Box) (p : Input) : Prop :=
  Direct.entryOK d (entry p) = true ∧ Direct.NatLoss.CellReady d (entry p) p.word

theorem direct {d : Box} {ps : List Input} (width : ℤ)
    (checks : ∀ p ∈ ps, directReady d p) :
    Direct.entriesOK d (grid ps width) = true ∧
    ∀ i < (grid ps width).n, ∃ c ∈ ps.map Input.word,
      Direct.NatLoss.CellReady d ((grid ps width).get i) c := by
  have point (i : ℕ) (hi : i < (grid ps width).n) :
      ∃ p ∈ ps, (grid ps width).get i = entry p := by
    have hu : i < ps.length := by simpa [grid,Direct.Grid.n] using hi
    refine ⟨ps[i], List.getElem_mem hu, ?_⟩
    simp [grid,Direct.Grid.get,hu]
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨p,hp,e⟩ := point i (List.mem_range.mp hi)
    rw [e]
    exact (checks p hp).1
  · intro i hi
    obtain ⟨p,hp,e⟩ := point i hi
    rw [e]
    exact ⟨p.word,List.mem_map_of_mem hp,(checks p hp).2⟩

end Sharp.Fixed.Cert.NodeInputs
