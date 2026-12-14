module

public import ProphetSecretary.Proofs.IID.MiddlePoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! The two outer sweeps may bound the surplus on the entire rate
interval or use its derivative and a separately enclosed midpoint.
Central cells supply the curvature on a neighborhood of each point. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Cover

def outer (x : ℝ) := x/10^8 < canonical x
def center (x : ℝ) := HasDerivAt canonical (deriv canonical x) x ∧
  HasDerivAt (deriv canonical) (deriv (deriv canonical) x) x ∧
  0.00799 ≤ deriv (deriv canonical) x

def Block (f : ℝ → Prop) (a b : ℤ) := ∀ x ∈ Icc (Q.val a) (Q.val b),
    Implements x (canonical x) ∧ f x

theorem Block.join {f : ℝ → Prop} {a b c : ℤ} (h : Block f a b) (g : Block f b c) :
    Block f a c := by
  intro x hx
  rcases le_total x (Q.val b) with h'|h'
  · exact h x ⟨hx.1,h'⟩
  · exact g x ⟨h',hx.2⟩

def good (b : ℤ) (q : Q) : Bool := decide (b < q.lo*10^8)

theorem direct {x y : ℝ} {a : ℤ} {q : Q} (hx : x ≤ Q.val a) (hy : q.Holds y)
    (h : good a q = true) : x/10^8 < y := by
  have he : Q.val a < Q.val (q.lo*10^8) := Q.val_lt.mpr (of_decide_eq_true h)
  apply lt_of_lt_of_le _ hy.1
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 10^8)]
  refine (hx.trans_lt he).trans_eq ?_
  simp only [Q.val,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_mul_eq_mul_div]

def shifted (a b m : ℤ) (q d : Q) : Q := q.add ((Q.mk (a-m) (b-m)).mul d)

theorem shift {a b m : ℤ} {q d : Q}
    (hm : Q.val m ∈ Icc (Q.val a) (Q.val b))
    (hq : q.Holds (canonical (Q.val m)))
    (hd : ∀ t ∈ Icc (Q.val a) (Q.val b),
      HasDerivAt canonical (deriv canonical t) t ∧ d.Holds (deriv canonical t))
    (h : good b (shifted a b m q d) = true) (x : ℝ) (hx : x ∈ Icc (Q.val a) (Q.val b)) :
    outer x := by
  have hh : (Q.mk (a-m) (b-m)).Holds (x-Q.val m) := by
    simp only [Q.Holds,sub_eq_add_neg,Q.val_add,Q.val_neg]
    exact ⟨add_le_add_left hx.1 _,add_le_add_left hx.2 _⟩
  suffices ∃ t ∈ Icc (Q.val a) (Q.val b),
      canonical x = canonical (Q.val m) + (x-Q.val m)*deriv canonical t by
    obtain ⟨t,ht,he⟩ := this
    unfold outer
    rw [he]
    exact direct hx.2 (hq.add (hh.mul (hd t ht).2)) h
  have mono {u v : ℝ} (hu : Q.val a ≤ u) (hv : v ≤ Q.val b) (h : u < v) :
      ∃ t ∈ Icc (Q.val a) (Q.val b), canonical v - canonical u =
        (v-u)*deriv canonical t := by
    have hc : ContinuousOn canonical (Icc u v) :=
      fun z hz => (hd z ⟨hu.trans hz.1,hz.2.trans hv⟩).1.continuousAt.continuousWithinAt
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope canonical (deriv canonical) h hc
      (fun z hz => (hd z ⟨hu.trans hz.1.le,hz.2.le.trans hv⟩).1)
    rw [eq_div_iff (sub_pos.mpr h).ne',mul_comm] at he
    exact ⟨t,⟨hu.trans ht.1.le,ht.2.le.trans hv⟩,he.symm⟩
  rcases lt_trichotomy (Q.val m) x with h'|h'|h'
  · obtain ⟨t,ht,he⟩ := mono hm.1 hx.2 h'
    exact ⟨t,ht,by linarith only [he]⟩
  · exact ⟨x,hx,by rw [h']; simp⟩
  · obtain ⟨t,ht,he⟩ := mono hx.1 hm.2 h'
    exact ⟨t,ht,by linarith only [he]⟩

def tick : ℤ := 10^37

theorem conclude (h₁ : Block outer (300*tick) (405*tick))
    (h₂ : Block center (405*tick) (410*tick))
    (h₃ : Block outer (410*tick) (550*tick))
    (left : 10^36 * canonical (anchorRate - 1/10^16) ≤ 196966)
    (middle : 196793 ≤ 10^36 * canonical anchorRate)
    (right : 10^36 * canonical (anchorRate + 1/10^16) ≤ 196969) :
    Bounds canonical ∧ ∀ l ∈ Icc (0.30:ℝ) 0.55, Implements l (canonical l) := by
  norm_num [Block,Q.val,Q.scale,tick] at h₁ h₂ h₃
  have C : ∀ x ∈ Icc (0.405:ℝ) 0.410, Implements x (canonical x) ∧ center x := by
    norm_num
    exact h₂
  have L : ∀ x ∈ Icc (0.30:ℝ) 0.405, Implements x (canonical x) ∧ outer x := by
    norm_num
    exact h₁
  have R : ∀ x ∈ Icc (0.410:ℝ) 0.55, Implements x (canonical x) ∧ outer x := by
    norm_num
    exact h₃
  refine ⟨⟨?_,?_,left,middle,right⟩,?_⟩
  · rintro x (h|h)
    · exact (L x h).2
    · exact (R x h).2
  · exact ⟨fun x hx => (C x hx).2.1.continuousAt.continuousWithinAt,
      deriv canonical,deriv (deriv canonical),fun x hx => (C x (Ioo_subset_Icc_self hx)).2⟩
  · intro l hl
    rcases le_total l 0.405 with h|h
    · exact (L l ⟨hl.1,h⟩).1
    rcases le_total l 0.410 with k|k
    · exact (C l ⟨h,k⟩).1
    · exact (R l ⟨k,hl.2⟩).1

end Sharp.IID.Middle.Cover
