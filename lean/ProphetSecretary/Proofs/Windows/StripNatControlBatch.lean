module

public import ProphetSecretary.Proofs.Windows.StripNatControl

/-! Read the controls of a time block in increasing probability order.
The first comparison starts at zero. Every other comparison uses the very
same column that the previous vertical and horizontal tests used. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Integer

structure Data where
  x : ℕ → ℕ
  right : ℕ → ℕ
  col : ℕ → Entry
  bill : ℕ → Charge

structure Band where
  s : ℕ
  l : ℕ
  h : ℕ
  B : ℕ
  n : ℕ
  offset : ℕ
  data : Data

namespace Band

def idx (b : Band) (j : ℕ) := Nat.add b.offset (Nat.sub j 1)
def knot (b : Band) (j : ℕ) := if Nat.beq j 0 then 0 else b.data.x (b.idx j)
def entry (b : Band) (j : ℕ) := if Nat.beq j 0 then origin else b.data.col (b.idx j)
def right (b : Band) (j : ℕ) := b.data.right (b.idx j)
def bill (b : Band) (j : ℕ) := b.data.bill (b.idx j)

def item (b : Band) (j : ℕ) :=
  let x := b.knot (j-1)
  let y := b.knot j
  Nat.ble (Nat.add x 1) y &&
    check b.s b.l b.h b.B x y (b.right j) (b.entry (j-1)) (b.entry j) (b.bill j)

def ok (b : Band) := Nat.ble 1 b.n && Nat.ble b.l b.B && Nat.ble b.B b.h &&
  (List.range' 1 b.n).all b.item

def pos (b : Band) (j : ℕ) := Integer.prob (b.knot j)
def column (b : Band) (j : ℕ) := (b.entry j).read.read
def fee (b : Band) (j : ℕ) := (b.bill j).read.read (b.knot j)

structure Valid (b : Band) : Prop where
  length : 1 ≤ b.s
  nonempty : 1 ≤ b.n
  weights : b.l ≤ b.B ∧ b.B ≤ b.h
  order : ∀ j, 1 ≤ j → j ≤ b.n → b.knot (j-1) < b.knot j ∧ b.knot j ≤ 2000 ∧ b.right j ≤ 1
  down : ∀ j, 1 ≤ j → j ≤ b.n →
    Check b.s (weight b.B) (b.pos j) (b.column j) (b.fee j)
  across : ∀ j, 1 ≤ j → j ≤ b.n → ∀ t : ℝ, (b.s = 1 → t = 1) →
    TimeCheck (Nat.beq (b.right j) 1) (weight b.l) (weight b.h) t
      (b.pos (j-1)) (b.pos j) (b.column (j-1)) (b.column j)

theorem valid {b : Band} (h : b.ok = true) : b.Valid := by
  simp only [ok,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range'] at h
  obtain ⟨⟨⟨hn,hl⟩,hh⟩,hi⟩ := h
  have localCheck (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ b.n) := by
    have v := hi j ⟨j-1,by omega,by omega⟩
    simp only [item,Bool.and_eq_true,Nat.ble_eq] at v
    exact And.intro v.1 (sound v.2)
  refine ⟨(localCheck 1 le_rfl hn).2.1,hn,⟨hl,hh⟩,?_,?_,?_⟩
  · intro j hj hj'
    obtain ⟨hxy,_,_,hy,hr,_⟩ := localCheck j hj hj'
    exact ⟨hxy,hy,hr⟩
  · intro j hj hj'
    obtain ⟨_,_,_,_,_,hd,_⟩ := localCheck j hj hj'
    simpa only [pos,column,fee,Int.cast_natCast] using vertical_sound hd
  · intro j hj hj' t ht
    obtain ⟨_,_,_,_,_,_,ha⟩ := localCheck j hj hj'
    refine side_sound ?_ ha
    intro ht'
    have hs : b.s ≠ 1 := fun e => ht' (ht e)
    simp [Bool.eq_false_iff,Nat.beq_eq,hs]

end Band

def Valid (bs : List Band) := ∀ b ∈ bs, b.Valid

theorem cons {b : Band} {bs : List Band} (h : b.ok = true) (hs : Valid bs) :
    Valid (b :: bs) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Band.valid h
  · exact hs u hu

theorem nil : Valid [] := by simp [Valid]

end Sharp.Windows.StripDP.NatControl
