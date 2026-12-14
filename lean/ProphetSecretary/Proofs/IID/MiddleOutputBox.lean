module

public import ProphetSecretary.Proofs.IID.MiddleOutputJet
import Mathlib.Tactic.Linarith

/-! Interval bounds for the surplus and its first two derivatives. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Output

def Covers (A : Jet Q) (a : Jet ℝ) :=
  A.v.Holds a.v ∧ A.d.Holds a.d ∧ A.dd.Holds a.dd

namespace Covers

variable {A B : Jet Q} {a b : Jet ℝ}

theorem zero : (Q.exact 0).Holds 0 := by simpa using Q.exact_holds 0

theorem const {x : ℝ} {X : Q} (hx : X.Holds x) :
    Covers (Jet.const boxOps X) (Jet.const realOps x) := ⟨hx,zero,zero⟩

theorem rate {l : ℝ} {L : Q} (hl : L.Holds l) :
    Covers (Jet.rate boxOps L) (Jet.rate realOps l) := ⟨hl,one_holds,zero⟩

theorem add (ha : Covers A a) (hb : Covers B b) :
    Covers (A.add B boxOps) (a.add b realOps) :=
  ⟨ha.1.add hb.1,ha.2.1.add hb.2.1,ha.2.2.add hb.2.2⟩

theorem sub (ha : Covers A a) (hb : Covers B b) :
    Covers (A.sub B boxOps) (a.sub b realOps) :=
  ⟨ha.1.sub hb.1,ha.2.1.sub hb.2.1,ha.2.2.sub hb.2.2⟩

theorem neg (ha : Covers A a) : Covers (A.neg boxOps) (a.neg realOps) :=
  ⟨ha.1.neg,ha.2.1.neg,ha.2.2.neg⟩

theorem mul (ha : Covers A a) (hb : Covers B b) :
    Covers (A.mul B boxOps) (a.mul b realOps) :=
  ⟨ha.1.mul hb.1,(ha.2.1.mul hb.1).add (ha.1.mul hb.2.1),
    ((ha.2.2.mul hb.1).add (ha.2.1.mul hb.2.1)).add
      ((ha.2.1.mul hb.2.1).add (ha.1.mul hb.2.2))⟩

theorem div (ha : Covers A a) (hb : Covers B b) (hp : B.v.positive = true) :
    Covers (A.div B boxOps) (a.div b realOps) := by
  have hv := ha.1.div hb.1 hp
  have hd := (ha.2.1.sub (hv.mul hb.2.1)).div hb.1 hp
  have hq := hd.mul hb.2.1
  exact ⟨hv,hd,((ha.2.2.sub (hq.add (hv.mul hb.2.2))).sub hq).div hb.1 hp⟩

theorem ex (ha : Covers A a) (hp : A.v.expOK = true) :
    Covers (A.ex boxOps) (a.ex realOps) := by
  have hv := ha.1.ex hp
  have hd := hv.mul ha.2.1
  exact ⟨hv,hd,(hd.mul ha.2.1).add (hv.mul ha.2.2)⟩

theorem ln (ha : Covers A a) (hp : A.v.logOK = true) :
    Covers (A.ln boxOps) (a.ln realOps) := by
  have hpos : A.v.positive = true := by
    simp only [Q.logOK,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [Q.positive,decide_eq_true_eq]
    linarith only [hp.1,(show (0:ℤ) < Q.scale by decide)]
  have hd := ha.2.1.div ha.1 hpos
  exact ⟨ha.1.ln hp,hd,(ha.2.2.sub (hd.mul ha.2.1)).div ha.1 hpos⟩

end Covers

theorem terminal_holds {l : ℝ} {L : Q} {t k z : Jet ℝ} {T K Z : Jet Q}
    (hl : L.Holds l) (ht : Covers T t) (hk : Covers K k) (hz : Covers Z z)
    (ho : ok L T.v K.v = true) :
    Covers (Jet.terminal boxOps L T K Z) (Jet.terminal realOps l t k z) := by
  simp only [ok,Bool.and_eq_true] at ho
  obtain ⟨⟨⟨⟨h₁,h₂⟩,hp⟩,hlog⟩,_⟩ := ho
  have hi := Covers.const one_holds
  have hc := Covers.const target_holds
  have hr := Covers.rate hl
  have he := hr.neg.ex h₁
  have hm := (hr.neg.mul (hi.sub ht)).ex h₂
  have hu := hm.add (((hc.mul hr).mul he).div hk hp)
  exact (hr.mul ((hi.sub hc).sub (he.mul hz))).add ((hk.mul hm).mul (hu.ln hlog))

end Sharp.IID.Middle.Output
