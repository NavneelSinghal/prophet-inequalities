module

public import ProphetSecretary.Proofs.Fixed.CertSignGraph
public import ProphetSecretary.Proofs.Fixed.CertSignCases

@[expose] public section

/- Make a kernel proof for each instruction, keeping its actual Lean
expression as the operand at uses. This avoids normalizing a whole
interval expression each time it appears in the final proposition. -/
meta section
open Lean Meta Sharp.Fixed.Cert Sharp.IID.Middle

namespace Sharp.Fixed.Cert.SignGraph

structure Value where
  src : Expr
  neg : Bool
  mag : Expr
  pf : Expr
  deriving Inhabited

def Value.sign (v : Value) := toExpr v.neg

structure State where
  tests : Array Expr := #[]
  refs : Array Expr := #[]
  seen : Std.HashMap Expr Expr := {}

abbrev Build := StateT State MetaM

def insist (b : Expr) : Build Expr := do
  let st ← get
  if let some p := st.seen[b]? then return p
  let p := mkFVar (← mkFreshFVarId)
  set (State.mk (st.tests.push b) (st.refs.push p) (st.seen.insert b p))
  return p

def op (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

def compileGraph (g : GraphState) (bits : Nat) : Build Value := do
  let mut vals : Array Value := #[]
  for i in [:g.rows.size] do
    let row := g.rows[i]!.splitOn " "
    let tag := row.head!
    let e := g.roots[i]!
    let ix := row.tail!.toArray.map (fun x => x.toNat?.getD 0)
    let v := fun j => vals[ix[j]!]!
    let branch := bits.testBit i
    let r : Value ← do
      if tag == "arg" then
        let yes ← insist (op ``safe #[e])
        pure <| Value.mk e false (op ``Int.toNat #[e]) (op ``Sign.arg #[e,yes])
      else if tag == "lit" then
        let a := mkRawNatLit ix[0]!
        pure <| Value.mk e false a (op ``Sign.input #[a])
      else if tag == "true" then
        let b := toExpr true
        pure <| Value.mk e false b (← mkEqRefl b)
      else
        let x := v 0
        let a := x.mag
        let pair := #[x.src,a,x.sign,x.pf]
        if tag == "neg" then
          pure <| Value.mk e (!x.neg) a (op ``Sign.opp pair)
        else if tag == "ex0" || tag == "ex1" then
          let yes ← insist (op ``Nat.ble #[a,mkConst ``NatHorner.S])
          let num := op ``Sign.poly #[x.sign,a]
          let den := mkConst ``NatHorner.den
          let one := mkRawNatLit 1
          if tag == "ex0" then
            let q := op ``Nat.div #[num,den]
            let pos ← insist (op ``Nat.ble #[one,q])
            pure <| Value.mk e false (op ``Nat.sub #[q,one]) (op ``Sign.exLo (pair ++ #[yes,pos]))
          else
            pure <| Value.mk e false (op ``Nat.add #[op ``Sign.up #[num,den],one])
              (op ``Sign.exHi (pair.push yes))
        else if tag == "decide" then
          pure <| Value.mk e false a (op ``Sign.decCheck #[x.src,a,e.getAppArgs[1]!,x.pf])
        else if tag == "ite" || tag.startsWith "ifQ" then
          let yes ← insist (if branch then a else op ``Bool.not #[a])
          let args := (if tag == "ite" then e else e.projExpr!).getAppArgs
          let p := #[args[1]!,a,args[2]!]
          let l := args[3]!
          let u := args[4]!
          if tag == "ite" then
            let y := v (if branch then 1 else 2)
            if args[0]!.isConstOf ``Bool then
              let n := if branch then ``Sign.chooseTrue else ``Sign.chooseFalse
              pure <| Value.mk e false y.mag
                (op n #[args[1]!,a,l,u,y.mag,args[2]!,x.pf,yes,y.pf])
            else
              let n := if branch then ``Sign.chooseYes else ``Sign.chooseNo
              pure <| Value.mk e y.neg y.mag
                (op n (#[l,u,y.sign,y.mag] ++ p ++ #[x.pf,yes,y.pf]))
          else
            let lo := tag == "ifQ0"
            let y := v ((if branch then 1 else 3) + if lo then 0 else 1)
            let n := if branch then (if lo then ``Sign.loYes else ``Sign.hiYes)
              else (if lo then ``Sign.loNo else ``Sign.hiNo)
            pure <| Value.mk e y.neg y.mag
              (op n (#[y.sign,y.mag] ++ p ++ #[l,u,x.pf,yes,y.pf]))
        else
          let y := v 1
          let b := y.mag
          let use := fun n => op n #[a,b]
          let two := #[x.src,y.src,a,b]
          let terms := #[x.pf,y.pf]
          let signed := #[x.src,y.src,x.sign,y.sign,a,b,x.pf,y.pf]
          let proof := fun n => op n (two ++ #[x.sign,y.sign] ++ terms)
          let single := fun n => op n (two ++ #[x.sign] ++ terms)
          let same := x.neg == y.neg
          match tag with
          | "hMul" => pure <| Value.mk e (x.neg != y.neg) (use ``Nat.mul) (proof ``Sign.times)
          | "hDiv" | "ceil" =>
            if y.neg then throwError "negative divisor {i}"
            let roundUp := x.neg == (tag == "hDiv")
            let n := if tag == "hDiv" then (if x.neg then ``Sign.divide1 else ``Sign.divide0)
              else (if x.neg then ``Sign.ceil1 else ``Sign.ceil0)
            pure <| Value.mk e x.neg (use (if roundUp then ``Sign.up else ``Nat.div))
              (op n (two ++ terms))
          | "min" | "max" =>
            let small := tag == "min"
            let neg := if small then x.neg || y.neg else x.neg && y.neg
            let m := if !same then (if neg == x.neg then a else b)
              else use (if small != neg then ``Sign.lesser else ``Sign.greater)
            if x.src == y.src then
              pure <| Value.mk e neg a (op (if small then ``Sign.minSelf else ``Sign.maxSelf) pair)
            else
              let n := if small then
                  if x.neg then (if y.neg then ``Sign.least11 else ``Sign.least10)
                  else (if y.neg then ``Sign.least01 else ``Sign.least00)
                else if x.neg then (if y.neg then ``Sign.most11 else ``Sign.most10)
                else (if y.neg then ``Sign.most01 else ``Sign.most00)
              pure <| Value.mk e neg m (op n (two ++ terms))
          | "hAdd" | "hSub" =>
            let add := tag == "hAdd"
            if add == same then
              let pr := if add then single ``Sign.plus
                else op ``Sign.minus #[x.src,y.src,x.sign,a,b,x.pf,y.pf]
              pure <| Value.mk e x.neg (use ``Nat.add) pr
            else
              let neg := if branch then x.neg else !x.neg
              let yes ← insist (op ``Nat.ble (if branch then #[b,a] else #[a,b]))
              let pr := if add then
                  op (if branch then ``Sign.diff else ``Sign.diff')
                    (two ++ #[toExpr neg,x.pf,y.pf,yes])
                else op (if branch then ``Sign.subLeft else ``Sign.subRight)
                  #[x.src,y.src,x.sign,a,b,x.pf,y.pf,yes]
              pure <| Value.mk e neg (op ``Nat.sub (if branch then #[a,b] else #[b,a])) pr
          | "le" =>
            pure <| Value.mk e false (op ``Sign.leTest #[x.sign,y.sign,a,b])
              (op ``Sign.leCheck signed)
          | "lt" =>
            pure <| Value.mk e false
              (op ``Bool.not #[op ``Sign.leTest #[y.sign,x.sign,b,a]]) (op ``Sign.ltCheck signed)
          | "Eq" =>
            if e.getAppArgs[0]!.isConstOf ``Bool then
              pure <| Value.mk e false a (op ``Sign.trueCheck #[x.src,a,x.pf])
            else
              pure <| Value.mk e false (op ``Sign.sameTest #[x.sign,y.sign,a,b])
                (op ``Sign.eqCheck signed)
          | "and" | "or" | "And" | "Or" =>
            let prop := tag == "And" || tag == "Or"
            let both := tag == "and" || tag == "And"
            let n := if prop then (if both then ``Sign.andCheck else ``Sign.orCheck)
              else (if both then ``Sign.andBool else ``Sign.orBool)
            pure <| Value.mk e false (use (if both then ``Bool.and else ``Bool.or))
              (op n ((if prop then two else #[x.src,a,y.src,b]) ++ terms))
          | _ => throwError "unknown graph instruction {tag}"
    vals := vals.push r
  let result := vals.back!
  let finalGuard ← insist result.mag
  return {result with pf := op ``Sign.checked #[result.src,result.mag,result.pf,finalGuard]}

end Sharp.Fixed.Cert.SignGraph
