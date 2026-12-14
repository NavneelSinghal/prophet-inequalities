module

public import ProphetSecretary.Proofs.Fixed.DirectCertData
public import ProphetSecretary.Proofs.Fixed.CertCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck


/-! Band::cell and Band::corrections in fixed/direct.cpp. The pair
penalty uses the lower cutoff and spent duration, the upper rate and
the upper bound on the cap. The three other terms use the same moment
enclosures as the raised comparison. -/

variable {d : Box} {n : Node} {e : Entry} {b : Bin} {l a G k x : ℝ}

def pair (d : Box) (n : Node) : Q :=
  if half ≤ n.r then Q.exact 0 else
    let a := Q.exact d.a.lo
    let s := Mt.clip ((Q.exact half).sub (Q.exact n.h))
    let t := Mt.clip ((Q.exact half).sub a)
    let w := ((((Q.exact Q.scale).sub (a.mul a)).byNat 2).mul s).add ((t.mul t).byNat 4)
    let extra := Mt.clip ((Q.exact d.H.hi).sub (Q.exact n.x))
    ((Q.exact d.l.hi).byNat 240).add (extra.mul w)

theorem pair_sound (hd : d.ok = true) (n : Node) :
    (pair d n).Holds ((d.band hd).pen (n.cell d) (Q.val d.H.hi)) := by
  unfold Band.pen
  simp only [Box.band,Node.cell,pair,← half_val,Q.val_le]
  split
  · simpa only [Q.val_zero] using Q.exact_holds 0
  have ha := Q.exact_holds d.a.lo
  have hs := Mt.clip_eq ((Q.exact_holds half).sub (Q.exact_holds n.h))
  have ht := Mt.clip_eq ((Q.exact_holds half).sub ha)
  have he := Mt.clip_eq ((Q.exact_holds d.H.hi).sub (Q.exact_holds n.x))
  have hw := ((((Q.exact_holds Q.scale).sub (ha.mul ha)).byNat 2 (by decide)).mul hs).add
    ((ht.mul ht).byNat 4 (by decide))
  simpa only [Q.val_scale,Nat.cast_ofNat,sq] using
    ((Q.exact_holds d.l.hi).byNat 240 (by decide)).add (he.mul hw)

def entryOK (d : Box) (e : Entry) : Bool :=
  let n := e.node
  below d.l.lo d.a.lo n.x n.r n.h && bracket d.l.hi d.a.hi n && momentsOK d n

def score (d : Box) (b : Bin) (n : Node) : Q :=
  let θ := (Q.exact half).add (b.k.byNat 12)
  let err := (Q.exact Q.scale).sub (b.k.sub d.l).ex
  (((θ.mul (prof d n)).sub (neg d n)).add (err.mul (late d n))).add (pair d n)

theorem score_sound (hd : d.ok = true) (hb : b.ok d = true)
    (hl : d.l.Holds l) (hk : b.k.Holds k) (hm : momentsOK d n = true) :
    (score d b n).Holds ((d.band hd).score (n.cell d) n.bracket l k +
      (d.band hd).pen (n.cell d) (Q.val d.H.hi)) := by
  obtain ⟨hp,hn,ht⟩ := moments hd hm
  have hθ : ((Q.exact half).add (b.k.byNat 12)).Holds (1/2+k/12) := by
    simpa only [half_val,Nat.cast_ofNat] using (Q.exact_holds half).add (hk.byNat 12 (by decide))
  have he : ((Q.exact Q.scale).sub (b.k.sub d.l).ex).Holds (1-exp (k-l)) := by
    simp only [Bin.ok,Bool.and_eq_true] at hb
    simpa only [Q.val_scale] using (Q.exact_holds Q.scale).sub ((hk.sub hl).ex hb.2)
  exact (((hθ.mul hp).sub hn).add (he.mul ht)).add (pair_sound hd n)

theorem loss_bound (hd : d.ok = true) (hb : b.ok d = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hk' : b.k.Holds k) (hk : k ∈ Ioc 0 l)
    (hH : cap l a 0 ≤ Q.val d.H.hi) (he : entryOK d e = true)
    (hx : x ∈ Icc (Q.val e.node.x) (Q.val e.node.y)) :
    (affine l a).L l k x + (affine l a).pair l (cap l a 0) x ≤ Q.val (score d b e.node).hi := by
  simp only [entryOK,Bool.and_eq_true] at he
  obtain ⟨⟨hu,hj⟩,hm⟩ := he
  obtain ⟨hr,hh,hU,hv⟩ := below_sound hu
  have hw : (d.band hd).Valid (e.node.cell d) := ⟨hr,hh,hU,hv⟩
  exact (Band.loss_le hl ha hk hH hw (bracket_sound hj) hx).trans
    (score_sound hd hb hl hk' hm).2

def accept (d : Box) (b : Bin) (f : ℤ → ℤ) (e : Entry) : Bool :=
  let regret := Q.exact (max 0 ((score d b e.node).hi - f e.node.x))
  decide (((Q.exact b.p).mul regret).hi ≤ e.loss)

theorem accept_sound {t : Tangent} {f : ℤ → ℤ} (hb : b.ok d = true) (hk' : b.k.Holds k)
    (hk : k ∈ Ioc 0 l) (hx : 0 ≤ Q.val e.node.x)
    (hf : ∀ x : ℤ, 0 ≤ x → Q.val (f x) ≤ t.line l a (cap l a 0) G k false (Q.val x))
    (h : accept d b f e = true) :
    success k * (Q.val (score d b e.node).hi -
      t.line l a (cap l a 0) G k false (Q.val e.node.x)) ≤ Q.val e.loss := by
  let z := max 0 ((score d b e.node).hi - f e.node.x)
  have hh := ((Q.exact_holds b.p).mul (Q.exact_holds z)).2
  refine le_trans ?_ (hh.trans (Q.val_le.mpr (of_decide_eq_true h)))
  have hs : 0 ≤ success k := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hk.1.le))
  have hz : 0 ≤ Q.val z := zero_le_val (le_max_left _ _)
  have he := hf _ (Q.val_le.mp (Q.val_zero.trans_le hx))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hs)
    (mul_le_mul_of_nonneg_right (Bin.p_upper hb hk') hz)
  rw [show Q.val z = _ from Q.val_max _ _,val_sub]
  exact (sub_le_sub le_rfl he).trans (le_max_right _ _)

end Sharp.Fixed.Cert.Direct
