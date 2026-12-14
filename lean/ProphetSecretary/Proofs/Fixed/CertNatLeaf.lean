module

public import ProphetSecretary.Proofs.Fixed.CertNatBins

/-! Check a consecutive list of marks for every bin at once. Each bin word
stores its six parameters and the credits at the cuts between chunks.
The cuts are identified by bit offsets. Joining two chunks uses the same
mark and credit offset on both sides, so no bin is restarted at a cut. -/

@[expose] public section
namespace Sharp.Fixed.Cert.NatBins
open IID.Middle

structure Entry where
  bin : Bin
  word : ℕ

def valid (d : Box) (e : Entry) : Bool :=
  (e.bin.ok d && tangentOK d e.bin) &&
    Fast.fastParams.val d e.bin (params e.word)

def runAll (es : List Entry) (cs : List ℕ) (left right : ℕ) : Bool :=
  let rev := cs.reverse
  es.all (fun e => part rev left right e.word)

def terminal (es : List Entry) (right : ℕ) : Bool :=
  es.all fun e => Nat.beq (get e.word right) 0

structure Segment (d : Box) (es : List Entry) (ns : List Node)
    (x y left right : ℕ) : Prop where
  nodes : ns.all (nodeOK d) = true
  run : ∀ e ∈ es, chunk d e.bin ns x (get e.word left) y (get e.word right) = true

variable {d : Box} {w : Root} {es : List Entry}
  {ns ms : List Node} {vs : List Values} {cs : List ℕ}
  {x y z left middle right : ℕ}

theorem segment (hp : es.all (valid d) = true)
    (hn : ns.all (nodeOK d) = true) (hv : prepared d ns vs = true)
    (hr : Fast.rowsOK d ns vs (cs.map row) = true)
    (he : edges y x cs = true) (hs : runAll es cs left right = true) :
    Segment d es ns x y left right := by
  refine ⟨hn, ?_⟩
  intro e hm
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp e hm)).2
  unfold runAll at hs
  exact of_prepared hv (checked (Fast.params h) hr he (List.all_eq_true.mp hs e hm))

theorem join (hl : Segment d es ns x y left middle)
    (hr : Segment d es ms y z middle right) :
    Segment d es (ns ++ ms) x z left right :=
  ⟨join_nodes hl.nodes hr.nodes, fun e hm => join_chunk (hl.run e hm) (hr.run e hm)⟩

private theorem all_bins
    (h : ∀ e ∈ es, (e.bin.ok d && tangentOK d e.bin) = true ∧
      ∃ B, chunk d e.bin ns 0 B Q.scale 0 = true) :
    binsOK d ns (es.map Entry.bin) = true := by
  induction es with
  | nil => exact nil_bins
  | cons e es ih =>
    obtain ⟨ht,B,hb⟩ := h e (List.mem_cons_self ..)
    exact cons_bin ht hb (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The first mark is zero. At the opposite endpoint every bin starts
at the unit mark with zero credit, as required by the original checker. -/
theorem finish (ha : header d w (es.map Entry.bin) = true)
    (hp : es.all (valid d) = true) (ht : terminal es right = true)
    (hs : Segment d es ns 0 S left right) :
    (Leaf.mk d w ns (es.map Entry.bin)).check = true := by
  refine finish_leaf ha hs.nodes (all_bins ?_)
  intro e hm
  refine ⟨(Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp e hm)).1, get e.word left, ?_⟩
  unfold terminal at ht
  have he := Nat.beq_eq.mp (List.all_eq_true.mp ht e hm)
  have h := hs.run e hm
  rw [he,show (S : ℤ) = Q.scale by decide] at h
  exact h

end Sharp.Fixed.Cert.NatBins
