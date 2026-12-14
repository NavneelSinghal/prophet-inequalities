module

public import ProphetSecretary.Proofs.IID.MiddleFieldsData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Evaluation of the encoded constants, the Horner recursions, and
the two vector fields. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Fields
open Expr

theorem cInt_val : Q.val cInt = lower := by norm_num [Q.val,Q.scale,cInt,lower]
theorem δInt_val : Q.val δInt = δ := by norm_num [Q.val,Q.scale,δInt,δ]
theorem τInt_val : Q.val τInt = τ := by norm_num [Q.val,Q.scale,τInt,τ]
theorem shapeInt_val : shapeInt.map Q.val = shapeCoeffs := by
  norm_num [Q.val,Q.scale,shapeInt,shapeCoeffs]

variable {n : ℕ} (t : ℝ) (x : Fin n → ℝ)

private theorem eval_sub (a b : Expr n) : eval t x (sub a b) = eval t x a - eval t x b := by
  rw [sub,eval,eval,sub_eq_add_neg]

private theorem eval_one : eval t x one = 1 := Q.val_scale
private theorem eval_two : eval t x two = 2 := by rw [two,eval,Q.val_add,Q.val_scale,one_add_one_eq_two]
private theorem eval_z : eval t x z = 2*t-1 := by rw [z,eval_sub,eval,eval_two,eval,eval_one]
private theorem eval_w : eval t x w = t*(1-t) := by rw [w,eval,eval,eval_sub,eval_one,eval]

private theorem horner (cs : List ℤ) :
    eval t x (shape cs) = shapeVal (cs.map Q.val) (2*t-1) ∧
    eval t x (slope cs) = shapeSlope (cs.map Q.val) (2*t-1) := by
  induction cs with
  | nil => simp only [shape,slope,eval,Q.val_zero,List.map_nil,shapeVal,shapeSlope,and_self]
  | cons c cs ih =>
    simp only [shape,slope,eval,eval_z,ih.1,ih.2,List.map_cons,shapeVal,shapeSlope,and_self]

theorem eval_early : eval t x early = σ t := by
  simp only [early,eval,eval_w,τInt_val,(horner t x shapeInt).1,shapeInt_val,σ,ψ]

theorem eval_speed : eval t x speed = σ' t := by
  simp only [speed,eval,eval_sub,eval_one,eval_two,eval_w,τInt_val,(horner t x shapeInt).1,
    (horner t x shapeInt).2,shapeInt_val,σ',ψ,ψ']

private theorem eval_four (x : Fin 4 → ℝ) (a b c d : Expr 4) :
    (fun i => eval t x (![a,b,c,d] i)) = ![eval t x a,eval t x b,eval t x c,eval t x d] := by
  funext i
  fin_cases i <;> rfl

private theorem eval_seven (x : Fin 7 → ℝ) (a b c d e f g : Expr 7) :
    (fun i => eval t x (![a,b,c,d,e,f,g] i)) =
      ![eval t x a,eval t x b,eval t x c,eval t x d,eval t x e,eval t x f,eval t x g] := by
  funext i
  fin_cases i <;> rfl

theorem eval_first (x : Fin 4 → ℝ) :
    (fun i => eval t x (first i)) =
      let l := x 0
      let v := (l-δ)*t
      let ω := (l-δ)*lower*exp (-v)/(1-x 1)
      ![0,ω/x 2,-v*ω,ω*exp (l*x 1)] := by
  simp only [first,eval_four,eval,eval_sub,eval_one,cInt_val,δInt_val,Q.val_zero]

theorem eval_second (y : Fin 7 → ℝ) :
    (fun i => eval t y (second i)) =
      let l := y 0
      let v := l-δ+δ*t
      let ω := (δ*lower*exp (-v)-σ' t*y 6)/(1-y 1)
      ![0,ω/y 2,-v*ω,ω*exp (l*y 1)+(l-v)*exp (l*σ t)*y 6*σ' t,
        σ' t*(1-σ t)*y 5*exp (y 4)/lower,-σ' t*y 4*y 5,σ' t*(y 5-v*y 6)] := by
  simp only [second,eval_seven,eval,eval_sub,eval_one,eval_early,eval_speed,
    cInt_val,δInt_val,Q.val_zero]

end Sharp.IID.Middle.Fields
