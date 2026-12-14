module

public import ProphetSecretary.Proofs.Fixed.CertTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The direct tangent in fixed/direct.cpp. The cap uses the unraised
root zero. The two formulas for N are enclosed separately whenever
a box crosses 1/2. Grouping the coefficient of H before interval
multiplication keeps the subtraction of σ H in the same expression. -/
@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck
variable {d : Box} {b : Bin} {l a G k : ℝ}

def directCapOK (d : Box) : Bool :=
  capOK d && decide (d.z.lo ≤ 0 ∧ 0 ≤ d.z.hi)

private theorem direct_cap (hd : d.ok = true) (hcap : directCapOK d = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hG : G ∈ Icc 1 (1+l*cap l a 0)) :
    d.H.Holds (cap l a 0) ∧ d.G.Holds G := by
  simp only [directCapOK,Bool.and_eq_true,decide_eq_true_eq] at hcap
  have hz : d.z.Holds 0 :=
    ⟨(Q.val_le.mpr hcap.2.1).trans Q.val_zero.le,Fit.val_nonneg hcap.2.2⟩
  apply cap_mem hd hcap.1 hl ha hz
  rw [mul_zero,sub_zero,div_one]
  exact ⟨hG.1,hG.2.trans (le_max_right _ _)⟩

theorem directCap_sound (hd : d.ok = true) (hcap : directCapOK d = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hG : G ∈ Icc 1 (1+l*cap l a 0)) :
    cap l a 0 ≤ Q.val d.H.hi :=
  (direct_cap hd hcap hl ha hG).1.2

namespace Coeff
open Fit

def choose (d : Box) (x y : Q) : Q :=
  if Q.scale ≤ 2*d.a.lo then x else
  if 2*d.a.hi < Q.scale then y else ⟨min x.lo y.lo,max x.hi y.hi⟩

private theorem choose_mem {X Y : Q} {x y : ℝ} (ha : d.a.Holds a)
    (hx : X.Holds x) (hy : Y.Holds y) :
    (choose d X Y).Holds (if 1/2 ≤ a then x else y) := by
  have he (v : ℤ) : Q.val (2*v) = 2*Q.val v := by
    unfold Q.val
    push_cast
    ring
  unfold choose
  split
  · rename_i h
    have hh := Q.val_le.mpr h
    rw [Q.val_scale,he] at hh
    rwa [ite_eq_left (show 1/2 ≤ a by linarith only [hh,ha.1])]
  split
  · rename_i h
    have hh := Q.val_lt.mpr h
    rw [Q.val_scale,he] at hh
    rwa [ite_eq_right (show ¬ 1/2 ≤ a by linarith only [hh,ha.2])]
  simp only [Q.Holds,Q.val_min,Q.val_max]
  split
  · exact ⟨min_le_of_left_le hx.1,hx.2.trans (le_max_left _ _)⟩
  exact ⟨min_le_of_right_le hy.1,hy.2.trans (le_max_right _ _)⟩

def adjustment (d : Box) (b : Bin) : Q :=
  let T := d.l.ex.sub one
  let R := one.div d.a
  let N := choose d ((R.add T).mul T) (d.l.ex.mul ((d.l.mul (R.sub one)).add T))
  let P := T.div (one.sub d.a)
  let Z := sig d b
  high ((one.add (P.byNat 2)).add ((P.sub Z).mul d.H))
    (((one.add (T.byNat 2)).add ((d.a.byNat 2).mul N)).add ((N.sub Z).mul d.H))

private theorem adjustment_mem (hl : d.l.Holds l) (ha : d.a.Holds a)
    (he : d.l.expOK = true) (hp : d.a.positive = true)
    (hq : (one.sub d.a).positive = true) (hh : d.H.Holds (cap l a 0))
    (hσ : (sig d b).Holds (σ a k)) :
    (adjustment d b).Holds (Lstar l a (cap l a 0) - σ a k * cap l a 0) := by
  have hE := hl.ex he
  have ht := hE.sub hOne
  have hr := hOne.div ha hp
  have hm := (hl.mul (hr.sub hOne)).add ht
  rw [show l*(1/a-1)+(exp l-1) = l/a+odds l-l by unfold odds; ring] at hm
  have hn := choose_mem ha ((hr.add ht).mul ht) (hE.mul hm)
  have hu := ht.div (hOne.sub ha) hq
  have hv := hHigh ((hOne.add (Fit.half hu)).add ((hu.sub hσ).mul hh))
    (((hOne.add (Fit.half ht)).add ((Fit.half ha).mul hn)).add ((hn.sub hσ).mul hh))
  convert hv using 1
  · rfl
  unfold Lstar odds
  dsimp only
  rw [← max_sub_sub_right]
  congr 1 <;> ring


def slope (d : Box) (b : Bin) : Q :=
  let v := Q.exact b.w
  (v.mul two).sub ((v.mul v).mul (sig d b))

def offset (d : Box) (b : Bin) : Q :=
  let v := Q.exact b.w
  ((v.mul d.a).sub ((v.mul v).mul (adjustment d b))).div d.G

def ok (d : Box) (b : Bin) :=
  d.l.expOK && b.k.expOK && d.a.positive && (one.sub d.a).positive && d.G.positive &&
    decide (0 ≤ b.w ∧ 0 ≤ (slope d b).lo)

noncomputable def slopeReal (a k v : ℝ) := v*2-v^2*σ a k
noncomputable def offsetReal (l a k v H G : ℝ) :=
  (v*a-v^2*(Lstar l a H-σ a k*H))/G

private theorem estimates (ht : ok d b = true) (hl : d.l.Holds l) (ha : d.a.Holds a)
    (hk : b.k.Holds k) (hh : d.H.Holds (cap l a 0)) (hg : d.G.Holds G) :
    0 ≤ Q.val b.w ∧ 0 ≤ slopeReal a k (Q.val b.w) ∧
    (slope d b).Holds (slopeReal a k (Q.val b.w)) ∧
    (offset d b).Holds (offsetReal l a k (Q.val b.w) (cap l a 0) G) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨he,hk₀⟩,hp⟩,hq⟩,hg₀⟩,hv,hs⟩ := ht
  have hv₀ := (hk.ex hk₀).sub hOne
  have hσ : (sig d b).Holds (σ a k) :=
    hv₀.mul (hLow (hOne.div (hOne.sub ha) hq) ((hOne.div ha hp).add hv₀))
  have hL := adjustment_mem hl ha he hp hq hh hσ
  have hw := Q.exact_holds b.w
  have hw₂ := hw.mul hw
  rw [← sq] at hw₂
  have hsl : (slope d b).Holds (slopeReal a k (Q.val b.w)) :=
    (hw.mul hTwo).sub (hw₂.mul hσ)
  exact ⟨val_nonneg hv,(val_nonneg hs).trans hsl.1,hsl,
    ((hw.mul ha).sub (hw₂.mul hL)).div hg hg₀⟩

end Coeff

def tangentOK (d : Box) (b : Bin) : Bool :=
  directCapOK d && Fit.weightOK d b && Coeff.ok d b

def line (d : Box) (b : Bin) (x : ℤ) : ℤ :=
  ((Q.exact (Fit.weight d b)).mul
    (((Coeff.slope d b).mul (Q.exact x)).add (Coeff.offset d b))).lo

theorem tangent (hd : d.ok = true) (ht : tangentOK d b = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hk' : b.k.Holds k)
    (hG : G ∈ Icc 1 (1+l*cap l a 0)) (hk : k ∈ Ioc 0 l) :
    ∃ t : Tangent, t.valid l a k ∧ Monotone (t.line l a (cap l a 0) G k false) ∧
      ∀ x : ℤ, 0 ≤ x → Q.val (line d b x) ≤ t.line l a (cap l a 0) G k false (Q.val x) := by
  simp only [tangentOK,Bool.and_eq_true] at ht
  obtain ⟨hh,hg⟩ := direct_cap hd ht.1.1 hl ha hG
  have hu : a ∈ Icc (0:ℝ) 1 :=
    ⟨(d.band hd).left.le.trans ha.1,ha.2.trans (d.band hd).right.le⟩
  have hw := Fit.weight_mem_of_unit ht.1.2 hl ha hk' hu hk.1
  obtain ⟨hv,hs₀,hs₁,hi⟩ := Coeff.estimates ht.2 hl ha hk' hh hg
  let t : Tangent := ⟨Q.val b.w,Q.val (Fit.weight d b)⟩
  have he (x : ℝ) : t.line l a (cap l a 0) G k false x = t.weight *
      (Coeff.slopeReal a k t.w*x + Coeff.offsetReal l a k t.w (cap l a 0) G) := by
    have hm : 0 ≤ t.w^2/a := div_nonneg (sq_nonneg _) hu.1
    simp [Tangent.line,Coeff.slopeReal,Coeff.offsetReal,min_eq_left hm]
  refine ⟨t,⟨hv,hw⟩,?_,?_⟩
  · intro x y hxy
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hxy hs₀) le_rfl) hw.1
  intro x _
  rw [he]
  exact ((Q.exact_holds (Fit.weight d b)).mul ((hs₁.mul (Q.exact_holds x)).add hi)).1

end Sharp.Fixed.Cert.Direct
