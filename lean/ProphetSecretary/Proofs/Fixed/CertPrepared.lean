module

public import ProphetSecretary.Proofs.Fixed.CertChunks

@[expose] public section
namespace Sharp.Fixed.Cert
open IID.Middle

/-! The four intervals in a node's coefficient are independent of the bin.
Check their endpoints once, then use the same integers in each bin's sweep. -/

structure Values where
  prof : Q
  neg : Q
  late : Q
  cost : Q

def Values.coeff (v : Values) (n : Node) : Coeff :=
  ⟨n,v.prof,v.neg,v.late,v.cost⟩

def sameQ (u v : Q) : Bool := u.lo == v.lo && u.hi == v.hi

private theorem sameQ_iff (u v : Q) : sameQ u v = true ↔ u = v := by
  cases u
  cases v
  simp [sameQ]

def Values.matchesNode (v : Values) (d : Box) (n : Node) : Bool :=
  let c := prepare d n
  sameQ v.prof c.prof && sameQ v.neg c.neg && sameQ v.late c.late && sameQ v.cost c.C

private theorem matches_coeff {v : Values} {d : Box} {n : Node}
    (h : v.matchesNode d n = true) : v.coeff n = prepare d n := by
  simp only [Values.matchesNode,Bool.and_eq_true,sameQ_iff] at h
  obtain ⟨⟨⟨hp,hn⟩,hl⟩,hc⟩ := h
  rw [Values.coeff,hp,hn,hl,hc]
  rfl

def prepared (d : Box) : List Node → List Values → Bool
  | [], [] => true
  | n :: ns, v :: vs => v.matchesNode d n && prepared d ns vs
  | _, _ => false

def runPrepared (d : Box) (b : Bin) (s : ℤ × ℤ) :
    List Node → List Values → Option (ℤ × ℤ)
  | [], [] => some s
  | n :: ns, v :: vs => do
    let (y,B) ← runPrepared d b s ns vs
    let c := v.coeff n
    if n.y == y && accept d b (line d b) c B then
      some (n.x,update d b n c.C B)
    else none
  | _, _ => none

def chunkPrepared (d : Box) (b : Bin) (ns : List Node) (vs : List Values)
    (x B y C : ℤ) : Bool :=
  runPrepared d b (y,C) ns vs == some (x,B)

variable {d : Box} {b : Bin} {ns : List Node} {vs : List Values} {x B y C : ℤ}

private theorem runPrepared_eq {s : ℤ × ℤ} (hp : prepared d ns vs = true) :
    runPrepared d b s ns vs = runFrom d b s ns := by
  induction ns generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons => simp [prepared] at hp
  | cons n ns ih =>
    cases vs with
    | nil => simp [prepared] at hp
    | cons v vs =>
      simp only [prepared,Bool.and_eq_true] at hp
      rw [runPrepared,ih hp.2,matches_coeff hp.1,runFrom]

theorem of_prepared (hp : prepared d ns vs = true)
    (hc : chunkPrepared d b ns vs x B y C = true) : chunk d b ns x B y C = true := by
  rw [chunkPrepared,runPrepared_eq hp] at hc
  exact hc

end Sharp.Fixed.Cert
