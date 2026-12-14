module

public import ProphetSecretary.Proofs.Windows.StripInteger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The natural-number checks use a common offset for prices and another
for factors. Both endpoints must use the same offsets. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Integer

def Q : ℕ := 2^90
def H : ℕ := 2^53

structure Entry where
  top : ℕ
  f : ℕ
  tail : ℕ
  g : ℕ
  curv : ℕ

structure Charge where
  first : ℕ
  last : ℕ
  cost : ℕ
  debit : ℕ

def Entry.read (p : Entry) : Col :=
  ⟨(p.top:ℤ)-Q,(p.f:ℤ)-H,(p.tail:ℤ)-Q,(p.g:ℤ)-H,(p.curv:ℤ)-Q⟩

def Charge.read (c : Charge) : Bill :=
  ⟨(c.first:ℤ)-Q,(c.last:ℤ)-Q,(c.cost:ℤ)-Q,c.debit⟩

def origin : Entry := ⟨Q,H,Q,H,Q⟩

theorem origin_read : origin.read = ⟨0,0,0,0,0⟩ := by simp [origin,Entry.read]

def down (s B y : ℕ) (p : Entry) (c : Charge) :=
  let m := Nat.sub s 1
  let n := Nat.mul s s
  let d := Nat.mul (Nat.sub 2000 y) B
  let sk := Nat.mul s c.cost
  let mc := Nat.mul m p.curv
  let tail := Nat.add p.tail c.cost
  let top := Nat.add p.top Q
  Nat.ble (Nat.add mc (Nat.mul n c.first)) (Nat.add sk (Nat.mul (Nat.sub n 1) Q)) &&
  Nat.ble (Nat.mul n c.last) (Nat.add (Nat.add sk mc) (Nat.mul (Nat.mul m m) Q)) &&
  Nat.ble tail top &&
  Nat.ble (Nat.add tail (Nat.mul d p.f)) (Nat.add top (Nat.mul d (Nat.add p.g c.debit)))

def lineOK (dx r right bias a v b w : ℕ) :=
  let u := Nat.add a (Nat.mul dx bias)
  Nat.ble u (Nat.add b (Nat.mul dx v)) &&
  Nat.ble (Nat.add u (Nat.mul r w)) (Nat.add b (Nat.mul (Nat.add r dx) v)) &&
  (Nat.beq right 0 || Nat.ble u (Nat.add b (Nat.mul dx w)))

def across (s l h x y right : ℕ) (p q : Entry) :=
  let dx := Nat.sub y x
  let r := Nat.sub 2000 y
  lineOK dx r right (Nat.mul l H) p.top (Nat.mul l p.f) q.top (Nat.mul l q.f) &&
  lineOK dx r right (Nat.mul h H) p.tail (Nat.mul h p.g) q.tail (Nat.mul h q.g) &&
  (Nat.beq s 1 || lineOK dx r right (Nat.mul (Nat.add l h) H)
    (Nat.add (Nat.add p.top p.tail) p.curv) (Nat.add (Nat.mul l p.g) (Nat.mul h p.f))
    (Nat.add (Nat.add q.top q.tail) q.curv) (Nat.add (Nat.mul l q.g) (Nat.mul h q.f)))

def check (s l h B x y right : ℕ) (p q : Entry) (c : Charge) :=
  Nat.ble 1 s && Nat.ble y 2000 && Nat.ble x y && Nat.ble right 1 &&
  down s B y q c && across s l h x y right p q

private theorem plus (a b : ℕ) : Nat.add a b = a+b := rfl
private theorem times (a b : ℕ) : Nat.mul a b = a*b := rfl
private theorem minus (a b : ℕ) : Nat.sub a b = a-b := rfl

variable {s B x y right l h : ℕ} {p q : Entry} {c : Charge}

theorem down_sound (hs : 1 ≤ s) (hy : y ≤ 2000) (hd : down s B y p c = true) :
    vertical s B y p.read c.read = true := by
  simp only [down,plus,times,minus,Bool.and_eq_true,Nat.ble_eq] at hd
  obtain ⟨⟨⟨a,b⟩,d⟩,e⟩ := hd
  have hn : 1 ≤ s*s := Nat.mul_pos hs hs
  have h₁ := Int.ofNat_le.mpr a
  have h₂ := Int.ofNat_le.mpr b
  have h₃ := Int.ofNat_le.mpr d
  have h₄ := Int.ofNat_le.mpr e
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hs,
    Nat.cast_sub hn,Nat.cast_sub hy,Nat.cast_one,Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  apply decide_eq_true
  simp only [Entry.read,Charge.read]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]

private def pair (z bias a v : ℕ) : Integer.Pair := ⟨(a:ℤ)-z,(v:ℤ)-bias⟩

private theorem line_sound {bias a b v w : ℕ} (z : ℕ) (hx : x ≤ y) (hy : y ≤ 2000)
    (t : lineOK (y-x) (2000-y) right bias a v b w = true) :
    horizontal (Nat.beq right 1) x y (pair z bias a v) (pair z bias b w) = true := by
  simp only [lineOK,plus,times,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at t
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := t
  have a₁ := Int.ofNat_le.mpr h₁
  have a₂ := Int.ofNat_le.mpr h₂
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hx,
    Nat.cast_sub hy,Nat.cast_ofNat] at a₁ a₂
  apply decide_eq_true
  simp only [pair,Nat.beq_eq]
  refine ⟨?_,?_,?_⟩
  · linarith only [a₁]
  · linarith only [a₂]
  · intro hr
    have a₃ := Int.ofNat_le.mpr (h₃.resolve_left (by omega))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hx] at a₃
    linarith only [a₃]

private theorem start (p : Entry) (l : ℕ) :
    p.read.start l = pair Q (l*H) p.top (l*p.f) := by
  simp [Entry.read,Col.start,pair,mul_sub]

private theorem finish (p : Entry) (h : ℕ) :
    p.read.finish h = pair Q (h*H) p.tail (h*p.g) := by
  simp [Entry.read,Col.finish,pair,mul_sub]

private theorem middle (p : Entry) (l h : ℕ) :
    p.read.middle l h = pair (3*Q) ((l+h)*H) (p.top+p.tail+p.curv) (l*p.g+h*p.f) := by
  simp [Entry.read,Col.middle,pair]
  constructor <;> ring

theorem across_sound (hx : x ≤ y) (hy : y ≤ 2000)
    (ha : across s l h x y right p q = true) :
    side (Nat.beq right 1) l h x y p.read q.read (!Nat.beq s 1) = true := by
  simp only [across,minus,plus,times,Bool.and_eq_true,Bool.or_eq_true] at ha
  simp only [side,Bool.not_not,Bool.and_eq_true,Bool.or_eq_true]
  rw [start,start,finish,finish,middle,middle]
  exact ⟨⟨line_sound Q hx hy ha.1.1,line_sound Q hx hy ha.1.2⟩,
    ha.2.imp_right (line_sound (3*Q) hx hy)⟩

theorem sound (hc : check s l h B x y right p q c = true) :
    1 ≤ s ∧ x ≤ y ∧ y ≤ 2000 ∧ right ≤ 1 ∧ vertical s B y q.read c.read = true ∧
      side (Nat.beq right 1) l h x y p.read q.read (!Nat.beq s 1) = true := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs,hy⟩,hx⟩,hr⟩,hd⟩,ha⟩ := hc
  exact ⟨hs,hx,hy,hr,down_sound hs hy hd,across_sound hx hy ha⟩

end Sharp.Windows.StripDP.NatControl
