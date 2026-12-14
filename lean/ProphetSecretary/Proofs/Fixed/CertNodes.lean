module

public import ProphetSecretary.Proofs.Fixed.CertTrial
public import ProphetSecretary.Proofs.Fixed.CertMoments
public import ProphetSecretary.Proofs.Fixed.CertRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

def nodeOK (d : Box) (n : Node) : Bool :=
  n.basic d && below d.l.lo d.a.lo (n.mark d) n.r0 n.h0 &&
    (decide (d.z.lo < n.y) || above d.l.hi d.a.hi n.y n.ru' (upperH n)) &&
    bracket d.l.hi d.a.hi n && momentsOK d n

def prepare (d : Box) (n : Node) : Coeff :=
  ⟨n,prof d n,neg d n,late d n,cost d.q d.a.lo n.ru' (upperH n)⟩

theorem node_sound {d : Box} {n : Node} (hd : d.ok = true)
    (h : nodeOK d n = true) : (prepare d n).Valid d hd := by
  simp only [nodeOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,hl⟩,hu⟩,hj⟩,hm⟩ := h
  obtain ⟨hp,hn,ht⟩ := moments hd hm
  exact ⟨hb,below_sound hl,fun hy => above_sound (hu.resolve_left (not_lt.mpr hy)),
    bracket_sound hj,hp,hn,ht,cost_sound _ _ _ _⟩

theorem coeffs_valid {d : Box} {ns : List Node} (hd : d.ok = true)
    (h : ns.all (nodeOK d) = true) : ∀ c ∈ ns.map (prepare d), c.Valid d hd := by
  intro c hc
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hc
  exact node_sound hd (List.all_eq_true.mp h n hn)

/-- Bin endpoints may overlap. The running upper endpoint is the
right edge of the portion covered so far, starting at zero. -/
def cover (hi : ℤ) : ℤ → List Bin → Bool
  | x, [] => decide (hi ≤ x)
  | x, b::bs => decide (b.k.lo ≤ x) && cover hi b.k.hi bs

theorem cover_sound {hi x : ℤ} {bs : List Bin} {k : ℝ} (hc : cover hi x bs = true)
    (hl : Q.val x < k) (hu : k ≤ Q.val hi) : ∃ b ∈ bs, b.k.Holds k := by
  induction bs generalizing x with
  | nil =>
    simp only [cover,decide_eq_true_eq] at hc
    exact False.elim (hl.not_ge (hu.trans (Q.val_le.mpr hc)))
  | cons b bs ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt k (Q.val b.k.hi) with h|h
    · exact ⟨b,List.mem_cons_self ..,(Q.val_le.mpr hc.1).trans hl.le,h⟩
    obtain ⟨b',hm,hk⟩ := ih hc.2 h
    exact ⟨b',List.mem_cons_of_mem _ hm,hk⟩

structure Leaf where
  d : Box
  witness : Root
  nodes : List Node
  bins : List Bin

def Leaf.ready (u : Leaf) : Bool :=
  u.d.ok && rootOK u.d u.witness && u.nodes.all (nodeOK u.d) &&
    cover u.d.l.hi 0 u.bins

theorem ready_sound {u : Leaf} {l a z k : ℝ} (h : u.ready = true) (hl : u.d.l.Holds l)
    (ha : u.d.a.Holds a) (hr : centralRange l a) (hz : reference l a z) (hk : k ∈ Ioc 0 l) :
    ∃ hd : u.d.ok = true, u.d.z.Holds z ∧
      Q.val u.d.q ∈ Icc 0 (exp (-(Q.val u.d.l.hi))) ∧
      (∀ c ∈ u.nodes.map (prepare u.d), c.Valid u.d hd) ∧ (∃ b ∈ u.bins, b.k.Holds k) := by
  simp only [Leaf.ready,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hd,hw⟩,hn⟩,hb⟩ := h
  refine ⟨hd,root hd hw hl ha hr hz,?_,coeffs_valid hd hn,
    cover_sound hb (Q.val_zero.trans_lt hk.1) (hk.2.trans hl.2)⟩
  simp only [rootOK,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨_,_,hq⟩,he⟩,_⟩,_⟩,_⟩,_⟩ := hw
  exact Box.q_mem he hq

end Sharp.Fixed.Cert
