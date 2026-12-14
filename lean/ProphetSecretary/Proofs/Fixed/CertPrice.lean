module

public import ProphetSecretary.Proofs.Fixed.CertData
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck CheckMoment
variable {l a x s r h : ℤ}


/-! Enclose the explicit thresholds at the times suggested by
fixed/prelude.hpp, lines 51–56 and 103–106. The same formulas from
fix-num.tex 167–173 can be evaluated from the exponential using
40 fixed-point decimals. At time zero use the exact pending value,
and at the cutoff use the exact spent value. -/

def expArg (l s : ℤ) := (Q.exact l).neg.mul (Q.exact s)

def stepI (l : ℤ) (e : Q) :=
  ((Q.exact Q.scale).sub e).div (Q.exact l)

private theorem expArg_sound (he : (expArg l s).expOK = true) :
    (expArg l s).ex.Holds (exp (-Q.val l * Q.val s)) :=
  ((Q.exact_holds l).neg.mul (Q.exact_holds s)).ex he

private theorem stepI_sound {e : Q} {t : ℝ} (hl : (Q.exact l).positive = true)
    (he : e.Holds (exp (-Q.val l * t))) :
    (stepI l e).Holds (I (Q.val l) t) := by
  have hh := Q.exact_holds Q.scale
  rw [Q.val_scale] at hh
  exact (hh.sub he).div (Q.exact_holds l) hl

private theorem diff (s a : ℤ) : Q.val (s-a) = Q.val s - Q.val a := by
  simp only [sub_eq_add_neg,Q.val_add,Q.val_neg]

def vOK (l a s : ℤ) : Bool :=
  if s = a then true else (Q.exact l).positive && (expArg l (s-a)).expOK

def vBox (l a s : ℤ) : Q :=
  if s = a then Q.exact 0 else stepI l (expArg l (s-a)).ex

theorem vBox_sound (hc : vOK l a s = true) :
    (vBox l a s).Holds ((affine (Q.val l) (Q.val a)).v (Q.val s)) := by
  by_cases hs : s = a
  · subst s
    simpa [affine,I,vBox] using Q.exact_holds 0
  simp only [vOK,ite_eq_right hs,Bool.and_eq_true] at hc
  change (vBox l a s).Holds (I (Q.val l) (Q.val s-Q.val a))
  rw [vBox,ite_eq_right hs,← diff]
  exact stepI_sound hc.1 (expArg_sound hc.2)

def uOK (l a s : ℤ) : Bool :=
  if s = 0 then true else
    (Q.exact l).positive && (Q.exact s).positive &&
      (expArg l s).expOK && (expArg l (max (s-a) 0)).expOK

def uBox (l a s : ℤ) : Q :=
  if s = 0 then Q.exact 0 else
    let t := max (s-a) 0
    let e := (expArg l t).ex
    let u := ((Q.exact s).sub (stepI l (expArg l s).ex)).add (stepI l e)
    ((u.sub ((Q.exact t).mul e)).div (Q.exact l)).div (Q.exact s)

theorem uBox_sound (hc : uOK l a s = true) :
    (uBox l a s).Holds ((affine (Q.val l) (Q.val a)).U (Q.val s)) := by
  by_cases hs : s = 0
  · subst s
    simpa [affine,uBox] using Q.exact_holds 0
  simp only [uOK,ite_eq_right hs,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hl,hs'⟩,he⟩,ht⟩ := hc
  let t := max (s-a) 0
  have h₁ := stepI_sound hl (expArg_sound he)
  have h₂ := stepI_sound hl (expArg_sound ht)
  have h₃ := ((((Q.exact_holds s).sub h₁).add h₂).sub
    ((Q.exact_holds t).mul (expArg_sound ht))).div (Q.exact_holds l) hl
  have hh := h₃.div (Q.exact_holds s) hs'
  have hv : Q.val (max (s-a) 0) = pos (Q.val s-Q.val a) := by
    rw [Q.val_max,diff,Q.val_zero]; rfl
  simp only [uBox,ite_eq_right hs,affine]
  rw [div_div,mul_comm (Q.val l) (Q.val s)] at hh
  simp only [t,hv] at hh
  exact hh

end Sharp.Fixed.Cert
