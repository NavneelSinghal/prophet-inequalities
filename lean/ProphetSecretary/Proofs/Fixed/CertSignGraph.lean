module

public import ProphetSecretary.Proofs.Fixed.CertSignLogic
public meta import Lean

@[expose] public section

/- Extract the actual fixed node formulas. All proposed specializations
must still prove the original propositions in the kernel. -/
open Lean Meta Sharp.Fixed.Cert Sharp.IID.Middle
namespace Sharp.Fixed.Cert.SignGraph

def safe (x : ℤ) := decide (0 ≤ x)

def high (d : Box) (n : Node) (r : Fast.Row) : Prop :=
  nodeOK d n = true ∧ Fast.rowOK d n (NodeInputs.exactValues d n) r = true

def low (d : Box) (n : Node) (x p t f : ℤ) : Prop :=
  Direct.entryOK d ⟨n,0⟩ = true ∧ n.x = x ∧
  (prof d n).hi = p ∧ (late d n).hi = t ∧
  (Direct.pair d n).hi - (neg d n).lo + Q.scale = f ∧
  (prof d n).lo ≤ (prof d n).hi ∧ (late d n).lo ≤ (late d n).hi

meta section
structure GraphState where
  ids : Std.HashMap Expr Nat := {}
  canon : Std.HashMap String Nat := {}
  rows : Array String := #[]
  roots : Array Expr := #[]

abbrev M := StateT GraphState MetaM

def emitNode (s : String) : M Nat := do
  let c ← get
  if let some i := c.canon[s]? then return i
  let i := c.rows.size
  set { c with canon := c.canon.insert s i, rows := c.rows.push s }
  return i

partial def visit (e : Expr) : M Nat := do
  if let some i := (← get).ids[e]? then return i
  let i ← go e
  modify fun c => {c with ids := c.ids.insert e i, roots := if i == c.roots.size then c.roots.push e else c.roots}
  return i
where
  go (e : Expr) : M Nat := do
    let ns := e.getAppFn.constName?.getD .anonymous
    let args := e.getAppArgs
    if e.isFVar then return ← emitNode ("arg " ++ (← e.fvarId!.getUserName).toString)
    if let .proj type idx st := e then
      if type == ``Node && st.isFVar then
        let fields := #["x","y","r","h","r0","h0","ru","ru'","hu","hu'"]
        return ← emitNode ("arg Node." ++ fields[idx]!)
      let a := st.getAppArgs
      if st.isAppOf ``ite then
        unless type == ``Q do throwError "unexpected conditional projection {type}"
        let c ← visit a[1]!
        let l ← visit (.proj type 0 a[3]!)
        let u ← visit (.proj type 1 a[3]!)
        let y ← visit (.proj type 0 a[4]!)
        let z ← visit (.proj type 1 a[4]!)
        return ← emitNode s!"ifQ{idx} {c} {l} {u} {y} {z}"
      if st.isAppOf ``Q.ex then
        let z ← visit <| mkApp (mkConst (if idx == 0 then ``Q.lo else ``Q.hi)) a[0]!
        return ← emitNode s!"ex{idx} {z}"
      if st.isAppOf ``Box.H then return ← emitNode (if idx == 0 then "arg Hlo" else "arg Hhi")
      if let some v ← reduceProj? e then return ← visit v
      if let some v ← unfoldDefinition? st (ignoreTransparency := true) then return ← visit (.proj type idx v)
      let v ← whnfCore st
      if v != st then return ← visit (.proj type idx v)
    if e.isLet || e.isMData || e.isProj || e.getAppFn.isLambda then
      if let some v ← reduceProj? e then return ← visit v
      let v ← whnfCore e
      if v != e then return ← visit v
    if (ns == ``Q.lo || ns == ``Q.hi) && args[0]!.isAppOf ``Box.H then
      return ← emitNode ("arg H" ++ ns.getString!)
    if ns == ``Q.scale then return ← emitNode s!"lit {10^40}"
    if ns == ``half then return ← emitNode s!"lit {10^40/2}"
    if ns == ``Box.q then return ← emitNode "arg q"
    if ns == ``Q.lo || ns == ``Q.hi then
      let b := args[0]!.getAppFn.constName?.getD .anonymous
      if b == ``Box.l || b == ``Box.a || b == ``Box.z then
        return ← emitNode ("arg " ++ b.getString! ++ ns.getString!)
    if args.size == 1 && args[0]!.isFVar && (ns.getPrefix == ``Node || ns.getPrefix == ``Fast.Row) then
      return ← emitNode s!"arg {ns.getPrefix.getString!}.{ns.getString!}"
    if ns == ``Bool.true || ns == ``Bool.false then return ← emitNode ns.getString!
    if ns == ``OfNat.ofNat then return ← emitNode s!"lit {args[1]!}"
    if ns == ``Nat.cast || ns == ``Int.ofNat || ns == ``NatCast.natCast then
      let t ← whnf args.back!
      if let some n ← getNatValue? t then return ← emitNode s!"lit {n}"
    if e.getAppFn.isProj then
      if let some v ← reduceProj? e.getAppFn then return ← visit (mkAppN v args)
    if ns == ``Decidable.decide then return ← emitNode s!"decide {← visit args[0]!}"
    if ns == ``Q.expNum then return ← emitNode s!"exp {← visit args[0]!}"
    if ns == ``Neg.neg then return ← emitNode s!"neg {← visit args.back!}"
    if ns == ``ite then
      return ← emitNode s!"ite {← visit args[1]!} {← visit args[3]!} {← visit args[4]!}"
    if [``HAdd.hAdd,``HMul.hMul,``HSub.hSub,``HDiv.hDiv,``Min.min,``Max.max,``Q.ceil,``LE.le,``LT.lt,``Eq,
        ``And,``Or,``Bool.and,``Bool.or].contains ns then
      return ← emitNode s!"{ns.getString!} {← visit args[args.size-2]!} {← visit args.back!}"
    if let some v ← unfoldDefinition? e (ignoreTransparency := true) then return ← visit v
    if let some v ← reduceRecMatcher? e then return ← visit v
    throwError "cannot lower {ns} ({args.size} arguments) at {e}"


end
end Sharp.Fixed.Cert.SignGraph
