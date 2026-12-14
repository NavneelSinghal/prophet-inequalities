module

public import ProphetSecretary.Proofs.Fixed.CertNodeInputs

/-! Verify the regular mark grid by one pass over the checked node inputs.
Both the Boolean corner checker and the real corner inequalities can finish
the proof using the same verified bin and mark data. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.NatLoss
open IID.Middle NodeInputs

def regular (w : ℕ) : ℕ → List Input → Bool
  | i, [] => decide (i*w = S)
  | i, p :: ps =>
    decide (p.node.x = ↑(i*w) ∧ p.node.y = ↑((i+1)*w)) && regular w (i+1) ps

variable {w : ℕ} {ps : List Input}

private theorem positions {i : ℕ} (h : regular w i ps = true) :
    (i+ps.length)*w = S ∧ ∀ j (hj : j < ps.length),
      ps[j].node.x = ↑((i+j)*w) ∧ ps[j].node.y = ↑((i+j+1)*w) := by
  induction ps generalizing i with
  | nil => simpa [regular] using h
  | cons p ps ih =>
    simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,ht⟩ := ih h.2
    refine ⟨by simpa [Nat.add_assoc,Nat.add_comm 1] using hl, ?_⟩
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have h' := ht j (by simpa using hj)
      rw [show i+1+j = i+j.succ by omega] at h'
      exact h'

theorem regular_grid (hw : 0 < w) (h : regular w 0 ps = true) :
    (grid ps w).ok = true ∧
      ∀ i ≤ (grid ps w).n, (grid ps w).edge i = ↑(i*w) := by
  obtain ⟨hl,ht⟩ := positions h
  simp only [zero_add] at hl ht
  have size : (grid ps w).n = ps.length := by simp [grid, Grid.n]
  have get (i : ℕ) (hi : i < ps.length) : (grid ps w).get i = entry ps[i] := by
    simp [grid,Grid.get,hi]
  have edge (i : ℕ) (hi : i ≤ (grid ps w).n) : (grid ps w).edge i = ↑(i*w) := by
    rw [size] at hi
    rw [Grid.edge,size]
    rcases hi.eq_or_lt with rfl|hi
    · rw [ite_eq_left rfl,hl]; rfl
    · rw [ite_eq_right hi.ne,get i hi]; exact (ht i hi).1
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩,edge⟩
  · simp [edge 0 (Nat.zero_le _)]
  intro i hi
  have hlt := List.mem_range.mp hi
  have hp := hlt.trans_eq size
  apply decide_eq_true
  rw [edge i hlt.le,edge (i+1) hlt,Grid.loss,get i hp]
  have width : (grid ps w).width = w := rfl
  refine ⟨(ht i hp).2,?_,?_,Int.natCast_nonneg _⟩ <;> rw [Nat.succ_mul,Int.natCast_add] <;> omega

structure Ready (d : Box) (g : Grid) (bs : List Bin) (q : ℤ) : Prop where
  box : d.ok = true
  gridOK : g.ok = true
  entries : entriesOK d g = true
  covered : cover d.l.hi 0 bs = true
  bins : bs.all (fun b => b.ok d && tangentOK d b && rowOK d g b (line d b)) = true
  margin : marginOK d q = true

variable {d : Box} {g : Grid} {bs : List Bin} {q : ℤ}

theorem tests_append {rs ts cs : List ℕ}
    (hr : rs.all (testRow cs) = true) (ht : ts.all (testRow cs) = true) :
    (rs ++ ts).all (testRow cs) = true := by simp [hr,ht]

theorem prepareBins {rs : List ℕ}
    (hn : ∀ p ∈ ps, directReady d p) (hw : 0 < w)
    (hg : regular w 0 ps = true) (hd : d.ok = true)
    (hc : cover d.l.hi 0 bs = true) (hm : marginOK d q = true)
    (hb : checkBins d bs rs = true) (ht : rs.all (testRow (ps.map Input.word)) = true) :
    Ready d (grid ps w) bs q := by
  obtain ⟨he,h⟩ := NodeInputs.direct w hn
  exact ⟨hd,(regular_grid hw hg).1,he,hc,rows hb h ht,hm⟩

theorem Ready.check (h : Ready d g bs q) {u : Witness} (hw : cornersOK d g q u = true) :
    (Leaf.mk d g bs u q).check = true := by
  simp only [Leaf.check,h.box,h.gridOK,h.entries,h.covered,h.bins,hw,Bool.and_self]

def Ready.At (h : Ready d g bs q) (l a : ℤ) :=
  DirectCheck.Corner (Q.val l) (Q.val a) (g.cells h.gridOK) (Q.val q)

theorem Ready.covers (h : Ready d g bs q)
    (h₁ : h.At d.l.lo d.a.lo) (h₂ : h.At d.l.hi d.a.hi)
    (h₃ : h.At d.l.lo d.a.hi) (h₄ : h.At d.l.hi d.a.lo) :
    Covers d.l d.a := by
  intro l a G hl ha hG
  refine DirectCheck.Band.certify (c := g.cells h.gridOK) (d.band h.box) hl ha
    ⟨?_,margin_sound h.margin⟩ ?_
  · intro l hl a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl ha
    rcases hl with rfl|rfl <;> rcases ha with rfl|rfl
    · exact h₁
    · exact h₃
    · exact h₄
    · exact h₂
  intro k hk
  obtain ⟨b,hm,hk'⟩ := cover_sound h.covered (Q.val_zero.trans_lt hk.1) (hk.2.trans hl.2)
  have hh := List.all_eq_true.mp h.bins b hm
  simp only [Bool.and_eq_true] at hh
  obtain ⟨t,hv,hm',hf⟩ := tangent h.box hh.1.2 hl ha hk' hG hk
  have hcap := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh.1.2).1).1
  exact row_sound h.box h.gridOK h.entries hh.1.1 hl ha hk' hk
    (directCap_sound h.box hcap hl ha hG) hv hm' hf hh.2

end Sharp.Fixed.Cert.Direct.NatLoss
