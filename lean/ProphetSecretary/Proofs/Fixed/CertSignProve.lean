module

public import ProphetSecretary.Proofs.Fixed.CertSignBuild

@[expose] public section

meta section
open Lean Meta
namespace Sharp.Fixed.Cert.SignGraph

partial def collectTests (xs : Array Expr) (i j : Nat) : Expr :=
  if j ≤ i+1 then xs[i]!
  else
    let m := (i+j)/2
    op ``Bool.and #[collectTests xs i m,collectTests xs m j]

partial def projectTests (e h : Expr) (i j : Nat) : Array Expr :=
  if j ≤ i+1 then #[h]
  else
    let m := (i+j)/2
    let l := e.appFn!.appArg!
    let r := e.appArg!
    projectTests l (op ``Sign.leftGuard #[l,r,h]) i m ++
      projectTests r (op ``Sign.rightGuard #[l,r,h]) m j

def prove (key tag : Name) (size bits : Nat) : MetaM Unit := do
  let defn ← getConstInfo key
  lambdaTelescope defn.value! fun xs body => do
    let (_,g) ← (visit body).run {}
    unless g.rows.size == size && g.roots.size == size do
      throwError "expected {size} operations, got {g.rows.size} instructions and {g.roots.size} roots"
    let (result,st) ← (compileGraph g bits).run {}
    let tests := collectTests st.tests 0 st.tests.size
    let ty ← mkForallFVars xs (mkConst ``Bool)
    let val ← mkLambdaFVars xs tests
    addDecl <| .defnDecl {name:=tag,levelParams:=[],type:=ty,value:=val,hints:=.regular 1,safety:=.safe}
    let cond ← mkEq (op tag xs) (toExpr true)
    withLocalDeclD `h cond fun h => do
      let projections := projectTests tests h 0 st.tests.size
      unless projections.size == st.refs.size do throwError "wrong number of guards"
      let pf := result.pf.replaceFVars st.refs projections
      let target ← mkForallFVars (xs.push h) (op key xs)
      let proof ← mkLambdaFVars (xs.push h) pf
      addDecl <| .thmDecl {name:=tag ++ `sound,levelParams:=[],type:=target,value:=proof}

end Sharp.Fixed.Cert.SignGraph
