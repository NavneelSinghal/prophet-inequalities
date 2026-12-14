module

public import ProphetSecretary.Proofs.Fixed.CertData
import Mathlib.Tactic.NormNum

/-! Signed interval enclosures for the two moments and the credit at
a mark. The branch and all positive parts use the exact scaled inputs. -/
@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle

def costSq (x : ℤ) := (Q.exact x).mul (Q.exact x)
def costCube (x : ℤ) := (costSq x).mul (Q.exact x)

def meanLen (r h a : ℤ) : Q :=
  let v := ((costSq r).byNat 2).add ((Q.exact (Q.scale-a)).mul (Q.exact h))
  if h < a then v else v.sub ((costSq (h-a)).byNat 2)

def halfsq (r h a : ℤ) : Q :=
  if h < a then
    ((costCube r).byNat 6).add (((Q.exact (Q.scale-a)).mul (costSq h)).byNat 2)
  else
    let d := max (r-a) 0
    let m := (((costCube r).sub (costCube d)).add (costCube h)).sub (costCube (max r a))
    let v := ((Q.exact d).mul (costSq r)).add ((Q.exact (Q.scale-h)).mul (costSq h))
    (m.byNat 6).add (v.byNat 2)

def cost (q a r h : ℤ) : Q :=
  (((Q.exact (72*10^38)).mul (Q.exact q)).sub (meanLen r h a)).add
    ((Q.exact (Q.scale-q)).mul (halfsq r h a))

private theorem by_two {a : Q} {x : ℝ} (ha : a.Holds x) : (a.byNat 2).Holds (x/2) := by
  simpa only [Nat.cast_ofNat] using ha.byNat 2 (by decide)

private theorem by_six {a : Q} {x : ℝ} (ha : a.Holds x) : (a.byNat 6).Holds (x/6) := by
  simpa only [Nat.cast_ofNat] using ha.byNat 6 (by decide)

private theorem sq_sound (x : ℤ) : (costSq x).Holds (Q.val x ^ 2) := by
  rw [pow_two]
  exact (Q.exact_holds x).mul (Q.exact_holds x)

private theorem cube_sound (x : ℤ) : (costCube x).Holds (Q.val x ^ 3) := by
  rw [pow_succ]
  exact (sq_sound x).mul (Q.exact_holds x)

private theorem val_diff (x y : ℤ) : Q.val (x-y) = Q.val x - Q.val y := by
  rw [sub_eq_add_neg,Q.val_add,Q.val_neg,sub_eq_add_neg]

private theorem one_sub (x : ℤ) : (Q.exact (Q.scale-x)).Holds (1-Q.val x) := by
  simpa only [val_diff,Q.val_scale] using Q.exact_holds (Q.scale-x)

theorem meanLen_sound (r h a : ℤ) :
    (meanLen r h a).Holds (CheckMoment.length (Q.val r) (Q.val h) (Q.val a)) := by
  have hm := (by_two (sq_sound r)).add ((one_sub a).mul (Q.exact_holds h))
  simp only [meanLen,CheckMoment.length,Q.val_lt]
  split
  · exact hm
  · have hs := sq_sound (h-a)
    rw [val_diff] at hs
    exact hm.sub (by_two hs)

theorem halfsq_sound (r h a : ℤ) :
    (halfsq r h a).Holds (CheckMoment.halfsq (Q.val r) (Q.val h) (Q.val a)) := by
  simp only [halfsq,CheckMoment.halfsq,Q.val_lt]
  split
  · exact (by_six (cube_sound r)).add (by_two ((one_sub a).mul (sq_sound h)))
  · have hd : Q.val (max (r-a) 0) = pos (Q.val r-Q.val a) := by
      rw [Q.val_max,val_diff,Q.val_zero]; rfl
    have hm := (((cube_sound r).sub (cube_sound (max (r-a) 0))).add
      (cube_sound h)).sub (cube_sound (max r a))
    have hv := ((Q.exact_holds (max (r-a) 0)).mul (sq_sound r)).add
      ((one_sub h).mul (sq_sound h))
    rw [hd,Q.val_max] at hm
    rw [hd] at hv
    exact (by_six hm).add (by_two hv)

theorem cost_sound (q a r h : ℤ) :
    (cost q a r h).Holds (CheckMoment.cost (Q.val q) (Q.val a) (Q.val r) (Q.val h)) := by
  have hc : (Q.exact (72*10^38)).Holds 0.72 := by norm_num [Q.exact,Q.Holds,Q.val,Q.scale]
  exact ((hc.mul (Q.exact_holds q)).sub (meanLen_sound r h a)).add
    ((one_sub q).mul (halfsq_sound r h a))

end Sharp.Fixed.Cert
