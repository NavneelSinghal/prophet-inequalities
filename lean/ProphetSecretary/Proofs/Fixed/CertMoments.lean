module

public import ProphetSecretary.Proofs.Fixed.CertMomentK
public import ProphetSecretary.Proofs.Fixed.CertPrice
public import ProphetSecretary.Proofs.Fixed.CertArithmetic

/-! Enclosures for the three price moments entering the fee.
The two bracket errors use the price evaluations at the lower times. -/

@[expose] public section
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

def Mt.clip (x : Q) : Q := ⟨max x.lo 0,max x.hi 0⟩

theorem Mt.clip_eq {a : Q} {x : ℝ} (ha : a.Holds x) : (Mt.clip a).Holds (pos x) := by
  simp only [Mt.clip,Q.Holds,Q.val_max,Q.val_zero,pos]
  exact ⟨max_le_max ha.1 le_rfl,max_le_max ha.2 le_rfl⟩

def momentsOK (d : Box) (n : Node) : Bool :=
  let L := d.l.hi
  let A := d.a.hi
  (uOK L A n.ru && vOK L A n.hu) &&
  (Mt.upOK L A n.ru && Mt.prefOK L A n.hu && Mt.prefOK L A d.a.lo) &&
  (Mt.upOK d.l.lo d.a.lo n.r && Mt.KOK d.l.lo d.a.lo n.r n.h 0 A) &&
  (Mt.upOK L A (Mt.shift n.r half) && Mt.KOK L A n.r n.h half d.a.lo)

def prof (d : Box) (n : Node) : Q :=
  let L := d.l.hi
  let A := d.a.hi
  let y := Q.exact n.y
  let ru := (Q.exact n.ru').sub (Q.exact n.ru)
  let hu := (Q.exact n.hu').sub (Q.exact n.hu)
  let gap := (ru.mul (Mt.clip (y.sub (uBox L A n.ru)))).add
    (hu.mul (Mt.clip (y.sub (vBox L A n.hu))))
  ((Mt.prefU L A n.ru n.y).add (Mt.prefV L A n.hu n.y d.a.lo)).add gap

def neg (d : Box) (n : Node) : Q :=
  Mt.clip ((Mt.F d.l.lo d.a.lo n.r n.x).add
    (Mt.K d.l.lo d.a.lo n.r n.h 0 n.x d.a.hi))

def late (d : Box) (n : Node) : Q :=
  Mt.clip ((Mt.F d.l.hi d.a.hi (Mt.shift n.r half) n.y).add
    (Mt.K d.l.hi d.a.hi n.r n.h half n.y d.a.lo))

theorem moments {d : Box} {n : Node} (hd : d.ok = true) (hm : momentsOK d n = true) :
    let b := d.band hd
    (prof d n).Holds (b.prof (n.cell d) n.bracket) ∧ (neg d n).Holds (b.neg (n.cell d)) ∧
    (late d n).Holds (b.late (n.cell d)) := by
  simp only [momentsOK,Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨hU,hv⟩,⟨⟨hu₁,hv₁⟩,hv₂⟩⟩,⟨hf,hk⟩⟩,hf',hk'⟩ := hm
  constructor
  · have gru := ((Q.exact_holds n.ru').sub (Q.exact_holds n.ru)).mul
      (Mt.clip_eq ((Q.exact_holds n.y).sub (uBox_sound hU)))
    have ghu := ((Q.exact_holds n.hu').sub (Q.exact_holds n.hu)).mul
      (Mt.clip_eq ((Q.exact_holds n.y).sub (vBox_sound hv)))
    exact ((Mt.prefU_eq hu₁ n.y).add (Mt.prefV_eq hv₁ hv₂ n.y)).add (gru.add ghu)
  constructor
  · have he := Mt.K_eq hk n.x
    rw [Q.val_zero] at he
    exact Mt.clip_eq ((Mt.F_eq hf n.x).add he)
  · have he := Mt.K_eq hk' n.y
    have hi := Mt.F_eq hf' n.y
    rw [half_val] at he
    rw [Mt.shift_eq,half_val] at hi
    exact Mt.clip_eq (hi.add he)

end Sharp.Fixed.Cert
