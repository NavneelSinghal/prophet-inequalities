module

public import ProphetSecretary.Proofs.Fixed.CertData
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Enclosures for the cap and scale used in the raised-stream tangent.
Evaluate u at the two ordered endpoint pairs so that the rate in its
numerator and denominator is the same. -/
@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle

namespace Cap

def one := Q.exact Q.scale
def c72 := Q.exact (72*10^38)
def c723 := Q.exact (723*10^37)
def c277 := Q.exact (277*10^37)

def upperMax (X Y : Q) : Q := ⟨max X.lo Y.lo, max X.hi Y.hi⟩
def arg (l a : ℤ) := (Q.exact l).mul (Q.exact a)
def point (l a : ℤ) := ((arg l a).ex.sub one).div (Q.exact l)
def U (d : Box) : Q := ⟨(point d.l.lo d.a.lo).lo,(point d.l.hi d.a.hi).hi⟩
def den (d : Box) := one.sub (d.l.mul d.z)
def floor (d : Box) := upperMax (c72.mul d.l.neg.ex) ((U d).div (den d))
def denom (d : Box) := one.sub (c723.mul (one.sub d.l.neg.ex))
def baseG (d : Box) := one.div (den d)

theorem one_mem : one.Holds 1 := Q.val_scale ▸ Q.exact_holds Q.scale
theorem c72_mem : c72.Holds 0.72 := by norm_num [c72,Q.exact,Q.Holds,Q.val,Q.scale]
theorem c723_mem : c723.Holds 0.723 := by norm_num [c723,Q.exact,Q.Holds,Q.val,Q.scale]
theorem c277_mem : c277.Holds 0.277 := by norm_num [c277,Q.exact,Q.Holds,Q.val,Q.scale]

theorem max_mem {X Y : Q} {x y : ℝ} (hx : X.Holds x) (hy : Y.Holds y) :
    (upperMax X Y).Holds (max x y) := by
  simp only [upperMax,Q.Holds,Q.val_max]
  exact ⟨max_le_max hx.1 hy.1,max_le_max hx.2 hy.2⟩

private theorem point_mem {l a : ℤ} (hl : 0 < l) (he : (arg l a).expOK = true) :
    (point l a).Holds (u (Q.val l) (Q.val a)) :=
  ((((Q.exact_holds l).mul (Q.exact_holds a)).ex he).sub one_mem).div (Q.exact_holds l)
    (decide_eq_true hl)

private theorem mono {l r a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hr : l ≤ r) (hb : a ≤ b) :
    u l a ≤ u r b := by
  have hp := hl.trans_le hr
  have hs := convexOn_exp.secant_mono (a := 0) (x := l*a) (y := r*a)
    (mem_univ _) (mem_univ _) (mem_univ _) (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hr ha.le)
  rw [exp_zero,sub_zero,sub_zero] at hs
  have hu : u l a ≤ u r a := by
    unfold u
    field_simp at hs ⊢
    linarith
  exact hu.trans (div_le_div_of_nonneg_right (sub_le_sub
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hp.le)) le_rfl) hp.le)

theorem U_mem {d : Box} {l a : ℝ} (hd : d.ok = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a)
    (he : (arg d.l.lo d.a.lo).expOK = true) (hf : (arg d.l.hi d.a.hi).expOK = true) :
    (U d).Holds (u l a) := by
  simp only [Box.ok,decide_eq_true_eq] at hd
  have h₁ := Q.val_zero.ge.trans_lt (Q.val_lt.mpr hd.1)
  have h₂ := Q.val_zero.ge.trans_lt (Q.val_lt.mpr hd.2.2.1)
  have h₃ := hd.1.trans_le (Q.val_le.mp (hl.1.trans hl.2))
  exact ⟨(point_mem hd.1 he).1.trans (mono h₁ h₂ hl.1 ha.1),
    (mono (h₁.trans_le hl.1) (h₂.trans_le ha.1) hl.2 ha.2).trans (point_mem h₃ hf).2⟩

end Cap

open Cap

def Box.H (d : Box) : Q := (c723.sub (c277.mul (Cap.floor d))).div (denom d)

def Box.G (d : Box) : Q :=
  ⟨(baseG d).lo,max (baseG d).hi (one.add (d.l.mul d.H)).hi⟩

def capOK (d : Box) : Bool :=
  (arg d.l.lo d.a.lo).expOK && (arg d.l.hi d.a.hi).expOK && d.l.neg.expOK &&
    (den d).positive && (denom d).positive

theorem cap_mem {d : Box} {l a z G : ℝ} (hd : d.ok = true) (hc : capOK d = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hz : d.z.Holds z)
    (hs : G ∈ Icc (1/(1-l*z)) (max (1/(1-l*z)) (1+l*cap l a z))) :
    d.H.Holds (cap l a z) ∧ d.G.Holds G := by
  simp only [capOK,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨he,hf⟩,hq⟩,hp⟩,hm⟩ := hc
  have hu := U_mem hd hl ha he hf
  have hq' := hl.neg.ex hq
  have hden := one_mem.sub (hl.mul hz)
  have hfloor := max_mem (c72_mem.mul hq') (hu.div hden hp)
  have hcap : d.H.Holds (cap l a z) :=
    (c723_mem.sub (c277_mem.mul hfloor)).div (one_mem.sub (c723_mem.mul (one_mem.sub hq'))) hm
  have hbase := one_mem.div hden hp
  have hmax := max_mem hbase (one_mem.add (hl.mul hcap))
  exact ⟨hcap,hbase.1.trans hs.1,hs.2.trans hmax.2⟩

theorem cap_scale {d : Box} {l a z G : ℝ} (hd : d.ok = true) (hc : capOK d = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hz : d.z.Holds z)
    (_hr : centralRange l a) (_hν : reference l a z) (hs : scale l a z G) :
    d.H.Holds (cap l a z) ∧ d.G.Holds G :=
  cap_mem hd hc hl ha hz hs.2

end Sharp.Fixed.Cert
