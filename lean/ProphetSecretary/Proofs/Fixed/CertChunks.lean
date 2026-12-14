module

public import ProphetSecretary.Proofs.Fixed.CertAssembly

@[expose] public section
namespace Sharp.Fixed.Cert
open IID.Middle

/-! Checking consecutive pieces of a leaf separately. The sweep goes from
right to left. At each cut, the two checks must agree on both the mark
and the exact credit passed across the cut. -/

def header (d : Box) (w : Root) (bs : List Bin) : Bool :=
  d.ok && rootOK d w && cover d.l.hi 0 bs

def runFrom (d : Box) (b : Bin) (s : ℤ × ℤ) : List Node → Option (ℤ × ℤ)
  | [] => some s
  | n :: ns => do
    let (y,B) ← runFrom d b s ns
    let c := prepare d n
    if n.y == y && accept d b (line d b) c B then
      some (n.x,update d b n c.C B)
    else none

def chunk (d : Box) (b : Bin) (ns : List Node) (x B y C : ℤ) : Bool :=
  runFrom d b (y,C) ns == some (x,B)

def binsOK (d : Box) (ns : List Node) (bs : List Bin) : Bool :=
  bs.all (fun b => b.ok d && tangentOK d b &&
    passes d b (line d b) (ns.map (prepare d)))

variable {d : Box} {w : Root} {b : Bin} {bs : List Bin}
  {ns ms : List Node} {x B y C z D : ℤ}

private theorem runFrom_append {s t : ℤ × ℤ} (h : runFrom d b s ms = some t) :
    runFrom d b s (ns ++ ms) = runFrom d b t ns := by
  induction ns with
  | nil => exact h
  | cons n ns ih => rw [List.cons_append,runFrom,ih,runFrom]

private theorem runFrom_scale :
    run d b (line d b) (ns.map (prepare d)) = runFrom d b (Q.scale,0) ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons,run,ih,runFrom]
    rfl

theorem join_chunk (hl : chunk d b ns x B y C = true)
    (hr : chunk d b ms y C z D = true) :
    chunk d b (ns ++ ms) x B z D = true := by
  simp only [chunk,beq_iff_eq] at hl hr ⊢
  exact (runFrom_append hr).trans hl

theorem join_nodes (hl : ns.all (nodeOK d) = true)
    (hr : ms.all (nodeOK d) = true) :
    (ns ++ ms).all (nodeOK d) = true := by
  rw [List.all_append, hl, hr]
  rfl

theorem nil_bins : binsOK d ns [] = true := rfl

theorem cons_bin (ht : (b.ok d && tangentOK d b) = true)
    (hc : chunk d b ns 0 B Q.scale 0 = true) (hr : binsOK d ns bs = true) :
    binsOK d ns (b :: bs) = true := by
  simp only [chunk,beq_iff_eq] at hc
  unfold binsOK at hr ⊢
  rw [List.all_cons,hr,ht,passes,runFrom_scale,hc]
  rfl

theorem finish_leaf (ha : header d w bs = true) (hn : ns.all (nodeOK d) = true)
    (hb : binsOK d ns bs = true) :
    (Leaf.mk d w ns bs).check = true := by
  change (d.ok && rootOK d w && ns.all (nodeOK d) && cover d.l.hi 0 bs &&
    binsOK d ns bs) = true
  simpa only [header,hn,hb,Bool.and_true] using ha

end Sharp.Fixed.Cert
