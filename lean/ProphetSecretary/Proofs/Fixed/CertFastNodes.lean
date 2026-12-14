module

public import ProphetSecretary.Proofs.Fixed.CertFastExp

@[expose] public section
namespace Sharp.Fixed.Cert.Fast
open IID.Middle

/-! Specialize the original definitions by rewriting just the exponential.
Each function is paired with its equality proof so callers can use the
original checker without reducing the original arithmetic again. -/

def fastNode : {f : Box → Node → Bool // ∀ d n, nodeOK d n = f d n} := by
  refine' ⟨_,?_⟩
  swap
  intro d n
  simp only [nodeOK,below,above,bracket,pendingLo,spentLo,pendingHi,spentHi,
    uBox,vBox,ex_eq]
  rfl

def fastPrepare : {f : Box → Node → Coeff // ∀ d n, prepare d n = f d n} := by
  refine' ⟨_,?_⟩
  swap
  intro d n
  simp only [prepare,prof,neg,late,Box.q,uBox,vBox,Mt.prefU,Mt.prefV,Mt.F,Mt.K,
    Mt.psi,Mt.psi2,Mt.tail,Mt.pref,Mt.Up0,Mt.Up1,Mt.integT,Mt.integE,Mt.integI,Mt.expo,ex_eq]
  rfl

def prepared (d : Box) : List Node → List Values → Bool
  | [], [] => true
  | n :: ns, v :: vs =>
    let c := fastPrepare.val d n
    (sameQ v.prof c.prof && sameQ v.neg c.neg && sameQ v.late c.late && sameQ v.cost c.C) &&
      prepared d ns vs
  | _, _ => false

variable {d : Box} {ns : List Node} {vs : List Values}

theorem nodes (h : ns.all (fastNode.val d) = true) : ns.all (nodeOK d) = true := by
  rw [show nodeOK d = fastNode.val d from funext (fastNode.property d)]
  exact h

theorem values (h : prepared d ns vs = true) : Cert.prepared d ns vs = true := by
  induction ns generalizing vs with
  | nil => cases vs <;> exact h
  | cons n ns ih =>
    cases vs with
    | nil => exact h
    | cons v vs =>
      simp only [prepared,← fastPrepare.property,Bool.and_eq_true] at h
      simp only [Cert.prepared,Values.matchesNode,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

end Sharp.Fixed.Cert.Fast
