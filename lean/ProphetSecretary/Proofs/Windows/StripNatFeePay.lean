module

public import ProphetSecretary.Proofs.Windows.StripQuote
public import ProphetSecretary.Proofs.Windows.StripNatFeeGrid
public import ProphetSecretary.Proofs.Windows.StripKernelChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Pay the kernel controls from the recurrence bills. The common
multiplier for price comparisons is 4000 · 2^50 · 10^9. The quote has
already absorbed the lift in trillionths. -/

@[expose] public section
namespace Sharp.Windows.StripDP.Poly
open Sharp.Windows.Strip NatControl Integer

noncomputable def ends (z : Poly.Strip) (k s : ℕ) : Ends :=
  ⟨k/Strip.Q, k/Strip.Q + s/Strip.Q*(z.finish-z.start)⟩

def payPrefix (z : Poly.Strip) (first last : ℤ) (k s : ℕ) (q : TimeHinge.Quote) :=
  decide (4000*(k:ℤ)*10^9 ≤ 256*first + 2^52*q.first ∧
    (4000*(k:ℤ)+s*((z.e:ℤ)-z.a-1))*10^9 ≤ 256*last + 2^52*q.last)

def payCredit (b : Band) (j d : ℕ) :=
  decide (256*(2000-(b.knot j:ℤ))*(b.bill j).debit ≤ (b.s:ℤ)*((d:ℤ)-4*2^50))

def payEnd (z : Poly.Strip) (b : Band) (j k s d : ℕ) (q : TimeHinge.Quote) :=
  let c := (b.bill j).read
  payPrefix z c.first c.last k s q && payCredit b j d

def payMid (z : Poly.Strip) (b : Band) (j k s d : ℕ) (q : PricePair) :=
  let c := (b.bill j).read
  let extra : ℤ := 4000*(2:ℤ)^24*PackedPrice.extra q.low z.a z.l z.r
  decide (4000*(k:ℤ)*10^9 ≤ 256*c.first + 2^51*(q.left.first+q.right.first) + extra ∧
    (4000*(k:ℤ)+s*((z.e:ℤ)-z.a-1))*10^9 ≤
      256*c.last + 2^51*(q.left.last+q.right.last) + extra) && payCredit b j d

variable {z : Poly.Strip} {b : Band} {j k s d : ℕ} {first last : ℤ}

theorem payPrefix.sound {q : TimeHinge.Quote} (h : payPrefix z first last k s q = true) :
    Pays ⟨price first,price last,0,0⟩ (ends z k s) q.ends := by
  obtain ⟨f,l⟩ := of_decide_eq_true h
  have f' := (Int.cast_le (R:=ℝ)).mpr f
  have l' := (Int.cast_le (R:=ℝ)).mpr l
  push_cast at f' l'
  constructor <;> norm_num [ends,Strip.Q,Strip.start,Strip.finish,price,
    TimeHinge.Quote.ends,Endpoint.linePrice,StripChord.S] <;> linarith only [f',l']

theorem payCredit.sound (h : payCredit b j d = true) :
    (b.fee j).credit ≤ b.s * ((d:ℝ)/Strip.Q - 4) := by
  have hi := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true h)
  push_cast at hi
  norm_num [Band.fee,Charge.read,Bill.read,Integer.prob,factor,Strip.Q]
  linarith only [hi]

theorem payEnd.sound {q : TimeHinge.Quote} (h : payEnd z b j k s d q = true) :
    Pays (b.fee j) (ends z k s) q.ends ∧
    (b.fee j).credit ≤ b.s * ((d:ℝ)/Strip.Q - 4) := by
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨payPrefix.sound hp,payCredit.sound hc⟩

theorem payMid.sound {q : PricePair} (h : payMid z b j k s d q = true) :
    Pays (b.fee j) (ends z k s) (q.middle z.a z.l z.r) ∧
    (b.fee j).credit ≤ b.s * ((d:ℝ)/Strip.Q - 4) := by
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,payCredit.sound hc⟩
  obtain ⟨f,l⟩ := of_decide_eq_true hp
  have f' := (Int.cast_le (R:=ℝ)).mpr f
  have l' := (Int.cast_le (R:=ℝ)).mpr l
  push_cast at f' l'
  constructor <;> norm_num [Band.fee,Bill.read,price,ends,Strip.Q,Strip.start,Strip.finish,
    PricePair.middle,Ends.middle,PackedPrice.correction,TimeHinge.Quote.ends,
    Endpoint.linePrice,StripChord.S] <;> linarith only [f',l']

end Sharp.Windows.StripDP.Poly
