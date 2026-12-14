module

public import ProphetSecretary.Proofs.IID.CommonExp
public import ProphetSecretary.Proofs.IID.CommonInterval
public import ProphetSecretary.Proofs.IID.CommonTrap
import Mathlib.Tactic.Linarith

/-! Quadrature nodes carry rigorous enclosures of the admission time.
A link checks the trapezoidal increment and its local error, even when
a rate interval is subdivided. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Common.FP
open Box

def Box.ex (a : Box) : Box := ⟨max S (expLo a.l),expHi a.u⟩
def Box.em (a : Box) := one.div a.ex

theorem Box.Holds.ex {a : Box} {x : ℝ} (ha : a.Holds x) (hi : a.u ≤ 4*S) :
    a.ex.Holds (exp x) := by
  have he := (exp_bounds a.l ((val_le.mp (ha.1.trans ha.2)).trans hi)).1
  constructor
  · rw [Box.ex,val_max,val_one]
    exact max_le (one_le_exp_iff.mpr ha.nonneg) (he.trans (exp_le_exp.mpr ha.1))
  · exact (exp_le_exp.mpr ha.2).trans (exp_bounds _ hi).2

theorem Box.Holds.em {a : Box} {x : ℝ} (ha : a.Holds x) (hi : a.u ≤ 4*S) :
    a.em.Holds (exp (-x)) := by
  rw [exp_neg,← one_div]
  exact one_holds.div (ha.ex hi) (lt_of_lt_of_le S_nat (le_max_left _ _))

def rest := one.sub target
theorem rest_holds : rest.Holds (1-g) := one_holds.sub target_holds g_mem.2.le

def den (q : ℕ) := (rest.mul (atN q).ex).add (target.mul (one.add (atN q)))
def integrand (q : ℕ) := target.div (den q)
theorem integrand_holds {q : ℕ} (hq : q ≤ 4*S) (hd : 0 < (den q).l) :
    (integrand q).Holds (φ g (val q)) :=
  target_holds.div ((rest_holds.mul ((atN_holds q).ex hq)).add
    (target_holds.mul (one_holds.add (atN_holds q)))) hd

structure Node where
  q : ℕ
  time : Box

namespace Node
def Good (a : Node) := a.time.Holds (θ g (val a.q))
def inc (a b : Node) :=
  ((atN (b.q-a.q)).mul ((integrand a.q).add (integrand b.q))).half
def err (a b : Node) := ce (up (up (b.q-a.q) (b.q-a.q)) (b.q-a.q)) 6
def advance (a b : Node) := (a.time.add (a.inc b))
def quad (a b : Node) : Bool :=
  decide (a.q ≤ b.q) && decide (b.q ≤ 4*S) &&
  decide (0 < (den a.q).l) && decide (0 < (den b.q).l) &&
  decide (b.time.l ≤ (a.advance b).l - a.err b) &&
  decide ((a.advance b).u + a.err b ≤ b.time.u)

private theorem error_le (a b : Node) (h : a.q ≤ b.q) :
    (val b.q-val a.q)^3/6 ≤ val (a.err b) := by
  rw [← val_sub h, pow_succ,sq]
  have hx := nn (b.q-a.q)
  have he := up_of (le_up (b.q-a.q) (b.q-a.q)) (le_refl _) hx
  exact (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 6)).trans
    (by simpa [err] using le_ce (up (up (b.q-a.q) (b.q-a.q)) (b.q-a.q)) 6)

theorem propagate {a b : Node} (ha : a.Good) (ht : a.quad b = true) : b.Good := by
  simp only [quad,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨h,hm⟩,hd⟩,hd'⟩,h₁⟩,h₂⟩ := ht
  have hw : (atN (b.q-a.q)).Holds (val b.q-val a.q) := by
    rw [← val_sub h]; exact atN_holds _
  have hx := (integrand_holds (h.trans hm) hd).add (integrand_holds hm hd')
  have hy : (a.advance b).Holds
      (θ g (val a.q)+(val b.q-val a.q)*(φ g (val a.q)+φ g (val b.q))/2) :=
    Box.Holds.add ha (hw.mul hx).half
  have he := abs_le.mp ((trap g _ _ g_mem (nn a.q) (val_le.mpr h)).trans (error_le a b h))
  constructor
  · refine (val_le.mpr h₁).trans ?_
    rw [val_sub_pos]
    exact max_le (by linarith only [he.1,hy.1]) (θ_nn g_mem (nn b.q))
  · apply le_trans _ (val_le.mpr h₂)
    rw [val_add]
    linarith only [he.2,hy.2]

def rate (a : Node) := atN a.q
def kBox (a : Node) := rest.add ((target.mul (one.add a.rate)).mul a.rate.em)
def arg (a : Node) := a.rate.mul (one.sub a.time)
def survival (a : Node) := a.kBox.mul a.arg.em
def y (a : Node) := a.rate.mul ((target.mul a.rate.em).div a.survival)
def offset (a : Node) := a.y.log1.div a.rate
def admit (a : Node) := one.sub a.offset
def ok (a : Node) : Bool :=
  decide (0 < a.q) && decide (a.q ≤ 4*S) && decide (a.time.u ≤ S) &&
  decide (a.arg.u ≤ 4*S) && decide (0 < a.survival.l) &&
  decide (a.y.ratio.u < S) && decide (a.offset.u ≤ S)

theorem endpoint {a : Node} (ha : a.Good) (hok : a.ok = true) :
    a.survival.Holds (A g (val a.q)) ∧ a.admit.Holds (h g (val a.q)) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hp,hq⟩,hm⟩,hn⟩,hd⟩,hr⟩,hu⟩ := hok
  have hx : a.rate.Holds (val a.q) := atN_holds _
  have he := hx.em hq
  have hk : a.kBox.Holds (k g (val a.q)) :=
    rest_holds.add ((target_holds.mul (one_holds.add hx)).mul he)
  have ht := ha.2.trans ((val_le.mpr hm).trans_eq val_one)
  have harg : a.arg.Holds (val a.q*(1-θ g (val a.q))) := hx.mul (one_holds.sub ha ht)
  have hs : a.survival.Holds (A g (val a.q)) := by
    rw [A,neg_mul]
    exact hk.mul (harg.em hn)
  have hy : a.y.Holds (val a.q*(g*exp (-val a.q)/A g (val a.q))) :=
    hx.mul ((target_holds.mul he).div hs hd)
  have hx' := (hy.log1 hr).div hx hp
  exact ⟨hs,one_holds.sub hx' (hx'.2.trans ((val_le.mpr hu).trans_eq val_one))⟩

end Node
end Sharp.IID.Common.FP
