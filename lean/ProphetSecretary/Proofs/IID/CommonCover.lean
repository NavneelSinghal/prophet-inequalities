module

public import ProphetSecretary.Proofs.IID.CommonNode
public import ProphetSecretary.Proofs.IID.CommonMonotone
public import ProphetSecretary.Proofs.IID.Common
import Mathlib.Tactic.Linarith

/-! A path always transports the quadrature enclosure. Its flag says
whether the cutoff inequalities are also needed on that range. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Common.FP
open Box

def Feasible (x : ℝ) : Prop := θ g x ≤ h g x ∧ h g x * A g x ≤ 1-g

def Link (d : Bool) (a b : Node) : Prop :=
  a.Good → b.Good ∧ (d = true → ∀ x ∈ Icc (val a.q) (val b.q), Feasible x)

def Node.margin (a b : Node) : Bool :=
  a.ok && b.ok && decide (b.time.u ≤ a.admit.l) &&
  decide ((b.admit.mul a.survival).u ≤ rest.l)

theorem Node.covers {a b : Node} (ha : a.Good) (hb : b.Good) (hm : a.margin b = true)
    (x : ℝ) (hx : x ∈ Icc (val a.q) (val b.q)) : Feasible x := by
  simp only [margin,Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨oa,ob⟩,ht⟩,hs⟩ := hm
  have ea := endpoint ha oa
  have eb := endpoint hb ob
  have hp : 0 < a.q := by
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at oa
    exact oa.1.1.1.1.1.1
  exact cell g _ _ _ g_mem (val_pos.mpr hp) hx
    (hb.2.trans ((val_le.mpr ht).trans ea.2.1))
    ((eb.2.mul ea.1).2.trans ((val_le.mpr hs).trans rest_holds.1))

theorem Link.trans {d : Bool} {a b c : Node} (h : Link d a b) (k : Link d b c) :
    Link d a c := by
  intro ha
  obtain ⟨hb,f⟩ := h ha
  obtain ⟨hc,p⟩ := k hb
  refine ⟨hc,fun hd x hx => ?_⟩
  rcases le_total x (val b.q) with h₁ | h₁
  · exact f hd x ⟨hx.1,h₁⟩
  · exact p hd x ⟨h₁,hx.2⟩

def step (d : Bool) (a b : Node) := a.quad b && (!d || a.margin b)

theorem step_link {d : Bool} {a b : Node} (hs : step d a b = true) : Link d a b := by
  rw [step,Bool.and_eq_true] at hs
  intro ha
  have hb := Node.propagate ha hs.1
  refine ⟨hb,fun hd => Node.covers ha hb ?_⟩
  simpa only [hd,Bool.not_true,Bool.false_or] using hs.2

def path (d : Bool) (b : Node) : Node → List Node → Bool
  | a, [] => step d a b
  | a, c::s => step d a c && path d b c s

theorem checked {d : Bool} {a b : Node} {s : List Node} (hp : path d b a s = true) :
    Link d a b := by
  induction s generalizing a with
  | nil => exact step_link hp
  | cons c s ih =>
    rw [path,Bool.and_eq_true] at hp
    exact (step_link hp.1).trans (ih hp.2)

def finalTest (a : Node) : Bool :=
  a.ok && decide (((a.admit.mul a.survival).add (target.mul a.rate.em)).u ≤ rest.l)

theorem final_bound {a : Node} (ha : a.Good) (hq : val a.q = 4) (ht : finalTest a = true) :
    g ≤ 1 - h g 4 * A g 4 - g*exp (-4) := by
  simp only [finalTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  have he := Node.endpoint ha ht.1
  have hh : a.q ≤ 4*S := by
    have ho := ht.1
    simp only [Node.ok,Bool.and_eq_true,decide_eq_true_eq] at ho
    exact ho.1.1.1.1.1.2
  have hu := ((he.2.mul he.1).add (target_holds.mul ((atN_holds _).em hh))).2.trans
    ((val_le.mpr ht.2).trans rest_holds.1)
  rw [hq] at hu
  linarith only [hu]

def origin : Node := ⟨0,⟨0,0⟩⟩
theorem solve {a b c e : Node}
    (i : Link false origin a) (j : Link true a b) (k : Link false b c) (m : Link true c e)
    (ha : val a.q = 0.01) (hb : val b.q = 0.30) (hc : val c.q = 0.55) (he : val e.q = 4)
    (hf : finalTest e = true) (I : Ranked) (hi : I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate) :
    0.722635390 ≤ I.ratio := by
  have hz : origin.Good := by simp [Node.Good,Box.Holds,origin]
  obtain ⟨gb,f⟩ := j (i hz).1
  obtain ⟨ge,p⟩ := m (k gb).1
  apply exterior g_mem _ (final_bound ge he hf) I hi
  intro x hx hr
  rcases le_total x 0.01 with hl|hl
  · exact small x ⟨hx.1,hl⟩
  rcases hr with h|h
  · exact f rfl x ⟨ha.trans_le hl,h.trans_eq hb.symm⟩
  · exact p rfl x ⟨hc.trans_le h,hx.2.trans_eq he.symm⟩

end Sharp.IID.Common.FP
