module

public import ProphetSecretary.Proofs.Fixed.CertTangentWeight
public import ProphetSecretary.Proofs.Fixed.CertCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two coefficients of the affine tangent for the raised-mark comparison.
The signed interval quotient for the offset covers both choices of
the denominator endpoint, including offsets of indeterminate sign. -/
@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle
variable {d : Box} {b : Bin} {l a z k G : ℝ}

namespace Fit

def sig (d : Box) (b : Bin) : Q :=
  let v := b.k.ex.sub one
  v.mul (low (one.div (one.sub d.a)) ((one.div d.a).add v))

def lipschitz (d : Box) : Q :=
  let T := d.l.ex.sub one
  let N := ((one.div d.a).add T).mul T
  high (one.add ((((one.byNat 2).add d.H).mul T).div (one.sub d.a)))
    ((one.add (T.byNat 2)).add (((d.a.byNat 2).add d.H).mul N))

def excess (d : Box) (b : Bin) := high (d.l.sub b.k) (Q.nat 0)
def eta (d : Box) (b : Bin) : Q :=
  let e := excess d b
  d.a.mul (one.sub ((e.mul e).byNat 12))
def omega (d : Box) (b : Bin) := (eta d b).mul (excess d b)
def slope (d : Box) (b : Bin) :=
  let w := Q.exact b.w
  (w.mul (two.add (omega d b))).sub ((w.mul w).mul (sig d b))
def offset (d : Box) (b : Bin) :=
  let w := Q.exact b.w
  let t := (w.mul d.a).mul (one.add ((two.mul (omega d b)).byNat 3))
  let v := (w.mul w).mul ((lipschitz d).sub ((sig d b).mul d.H))
  let m := low (w.mul (eta d b)) ((w.mul w).div d.a)
  ((t.sub v).add ((d.H.mul (excess d b)).mul m)).div d.G

def ok (d : Box) (b : Bin) :=
  d.l.expOK && b.k.expOK && d.a.positive && (one.sub d.a).positive && d.G.positive &&
    decide (0 ≤ b.w ∧ 0 ≤ (slope d b).lo)

private theorem lipschitz_mem (hl : d.l.Holds l) (ha : d.a.Holds a)
    (hh : d.H.Holds (cap l a z)) (hr : centralRange l a)
    (he : d.l.expOK = true) (hp : d.a.positive = true)
    (hq : (one.sub d.a).positive = true) :
    (lipschitz d).Holds (Lstar l a (cap l a z)) := by
  have ht := (hl.ex he).sub hOne
  have hn := ((hOne.div ha hp).add ht).mul ht
  have h₀ : 1/2 ≤ a := by linarith only [hr.2.1]
  simp only [Lstar,ite_eq_left h₀]
  exact hHigh (hOne.add ((((half hOne).add hh).mul ht).div (hOne.sub ha) hq))
    ((hOne.add (half ht)).add (((half ha).add hh).mul hn))

noncomputable def e (l a k : ℝ) := a*(1-(l-k)^2/12)
noncomputable def w (l a k : ℝ) := e l a k*(l-k)
noncomputable def slopeReal (l a k v : ℝ) := v*(2+w l a k)-v^2*σ a k
noncomputable def offsetReal (l a k v H G : ℝ) :=
  (v*a*(1+2*w l a k/3)-v^2*(Lstar l a H-σ a k*H) +
    H*(l-k)*min (v*e l a k) (v^2/a))/G

private theorem estimates (ht : ok d b = true) (hl : d.l.Holds l) (ha : d.a.Holds a)
    (hk : b.k.Holds k) (hh : d.H.Holds (cap l a z)) (hg : d.G.Holds G)
    (hr : centralRange l a) (hk' : k ∈ Ioc 0 l) :
    0 ≤ Q.val b.w ∧ 0 ≤ slopeReal l a k (Q.val b.w) ∧
    (slope d b).Holds (slopeReal l a k (Q.val b.w)) ∧
    (offset d b).Holds (offsetReal l a k (Q.val b.w) (cap l a z) G) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨he,hk₀⟩,hp⟩,hq⟩,hg₀⟩,hv,hs⟩ := ht
  have hL := lipschitz_mem hl ha hh hr he hp hq
  have hv₀ := (hk.ex hk₀).sub hOne
  have hσ : (sig d b).Holds (σ a k) :=
    hv₀.mul (hLow (hOne.div (hOne.sub ha) hq) ((hOne.div ha hp).add hv₀))
  have hx : (excess d b).Holds (l-k) := by
    have hh' := hHigh (hl.sub hk) (Q.nat_holds 0)
    rw [Nat.cast_zero,max_eq_left (sub_nonneg.mpr hk'.2)] at hh'
    exact hh'
  have hη : (eta d b).Holds (e l a k) := by
    have h₁ := (hx.mul hx).byNat 12 (by decide)
    rw [Nat.cast_ofNat,← sq] at h₁
    exact ha.mul (hOne.sub h₁)
  have hω : (omega d b).Holds (w l a k) := hη.mul hx
  have hw := Q.exact_holds b.w
  have hw₂ := hw.mul hw
  rw [← sq] at hw₂
  have hsl : (slope d b).Holds (slopeReal l a k (Q.val b.w)) :=
    (hw.mul (hTwo.add hω)).sub (hw₂.mul hσ)
  refine ⟨val_nonneg hv,(val_nonneg hs).trans hsl.1,hsl,?_⟩
  have h₃ := (hTwo.mul hω).byNat 3 (by decide)
  rw [Nat.cast_ofNat] at h₃
  exact ((((hw.mul ha).mul (hOne.add h₃)).sub (hw₂.mul (hL.sub (hσ.mul hh)))).add
    ((hh.mul hx).mul (hLow (hw.mul hη) (hw₂.div ha hp)))).div hg hg₀

end Fit


def tangentOK (d : Box) (b : Bin) : Bool :=
  capOK d && Fit.weightOK d b && Fit.ok d b

def line (d : Box) (b : Bin) (x : ℤ) : ℤ :=
  ((Q.exact (Fit.weight d b)).mul
    (((Fit.slope d b).mul (Q.exact x)).add (Fit.offset d b))).lo

theorem tangent (hd : d.ok = true) (ht : tangentOK d b = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hz : d.z.Holds z) (hk : b.k.Holds k)
    (hr : centralRange l a) (hν : reference l a z) (hs : scale l a z G) (hk' : k ∈ Ioc 0 l) :
    ∃ t : Tangent, t.valid l a k ∧ Monotone (t.line l a (cap l a z) G k true) ∧
      ∀ x : ℤ, 0 ≤ x → Q.val (line d b x) ≤ t.line l a (cap l a z) G k true (Q.val x) := by
  simp only [tangentOK,Bool.and_eq_true] at ht
  obtain ⟨hh,hg⟩ := cap_scale hd ht.1.1 hl ha hz hr hν hs
  have hw := Fit.weight_mem ht.1.2 hl ha hk hr hk'.1
  obtain ⟨hv,hs₀,hs₁,hi⟩ := Fit.estimates ht.2 hl ha hk hh hg hr hk'
  refine ⟨⟨Q.val b.w,Q.val (Fit.weight d b)⟩,⟨hv,hw⟩,?_,?_⟩
  · intro x y hxy
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hxy hs₀) le_rfl) hw.1
  intro x _
  exact ((Q.exact_holds (Fit.weight d b)).mul ((hs₁.mul (Q.exact_holds x)).add hi)).1

end Sharp.Fixed.Cert
