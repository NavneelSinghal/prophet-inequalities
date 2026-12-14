module

public import ProphetSecretary.Proofs.Fixed.CertFastNodes

/-! A bin uses only one endpoint of each coefficient. Check the signs and
the selected endpoints separately for the bin and the nodes, then reuse
the resulting integers for every pair. The offset may be negative. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Fast
open IID.Middle

structure Params where
  p : ℤ
  weight : ℤ
  slope : ℤ
  offset : ℤ
  theta : ℤ
  err : ℤ

structure Row where
  x : ℤ
  y : ℤ
  prof : ℤ
  neg : ℤ
  late : ℤ
  cost : ℤ

def theta (b : Bin) := (Q.exact half).add (b.k.byNat 12)
def err (d : Box) (b : Bin) := (Q.exact Q.scale).sub (b.k.sub d.l).ex
def adjusted (d : Box) (n : Node) (v : Values) :=
  v.prof.add (if half ≤ n.r then Q.exact 0 else (Q.exact d.l.hi).byNat 120)

def paramsOK (d : Box) (b : Bin) (p : Params) : Bool :=
  decide (b.p = p.p ∧ Fit.weight d b = p.weight ∧ 0 ≤ p.weight ∧
    (Fit.slope d b).lo = p.slope ∧ p.slope ≤ (Fit.slope d b).hi ∧
    (Fit.offset d b).lo = p.offset ∧ p.offset ≤ (Fit.offset d b).hi ∧
    (theta b).hi = p.theta ∧ 0 ≤ (theta b).lo ∧ (theta b).lo ≤ p.theta ∧
    (err d b).hi = p.err ∧ 0 ≤ p.err ∧ (err d b).lo ≤ p.err)

/-- The six parameters are checked just once per bin, using the same
specialization of the exponential as the independent coefficient check. -/
def fastParams : {f : Box → Bin → Params → Bool //
    ∀ d b p, paramsOK d b p = f d b p} := by
  refine' ⟨_,?_⟩
  swap
  intro d b p
  simp only [paramsOK,Bin.p,Fit.weight,Fit.varLower,Fit.den,Fit.average,Box.q,
    Fit.slope,Fit.offset,Fit.lipschitz,Fit.sig,Box.H,Box.G,Cap.floor,Cap.U,
    Cap.point,Cap.denom,err,ex_eq]
  rfl

theorem params {d : Box} {b : Bin} {p : Params} (h : fastParams.val d b p = true) :
    paramsOK d b p = true := (fastParams.property d b p).trans h

def rowOK (d : Box) (n : Node) (v : Values) (u : Row) : Bool :=
  decide (n.x = u.x ∧ n.y = u.y ∧ 0 ≤ u.x ∧
    (adjusted d n v).hi = u.prof ∧ 0 ≤ u.prof ∧ (adjusted d n v).lo ≤ u.prof ∧
    v.neg.lo = u.neg ∧ v.late.hi = u.late ∧ 0 ≤ v.late.lo ∧ v.late.lo ≤ u.late ∧
    (if n.y ≤ d.z.lo then max v.cost.lo 0 else 0) = u.cost)

def rowsOK (d : Box) : List Node → List Values → List Row → Bool
  | [], [], [] => true
  | n :: ns, v :: vs, u :: us => rowOK d n v u && rowsOK d ns vs us
  | _, _, _ => false

def test (p : Params) (u : Row) (B : ℤ) : Bool :=
  let cost := Q.ceil (p.theta * u.prof) Q.scale - u.neg + Q.ceil (p.err * u.late) Q.scale
  let score := p.weight * (p.slope * u.x / Q.scale + p.offset) / Q.scale
  decide (margin + cost ≤ score + B)

def advance (p : Params) (u : Row) (B : ℤ) : ℤ :=
  B + (u.y-u.x) * min (5*Q.scale) (u.cost*Q.scale/p.p) / Q.scale

def sweep (p : Params) (s : ℤ × ℤ) : List Row → Option (ℤ × ℤ)
  | [] => some s
  | u :: us => do
    let (y,B) ← sweep p s us
    if u.y == y && test p u B then some (u.x,advance p u B)
    else none

def passes (p : Params) (us : List Row) (x B y C : ℤ) : Bool :=
  sweep p (y,C) us == some (x,B)

private theorem product_hi {a b : Q} (ha : 0 ≤ a.lo) (ha' : a.lo ≤ a.hi)
    (hb : 0 ≤ b.hi) (hb' : b.lo ≤ b.hi) :
    (a.mul b).hi = Q.ceil (a.hi*b.hi) Q.scale := by
  have h₁ := mul_le_mul_of_nonneg_left hb' ha
  have h₂ := mul_le_mul_of_nonneg_left hb' (ha.trans ha')
  have h₃ := mul_le_mul_of_nonneg_right ha' hb
  simp only [Q.mul,max_eq_right h₁,max_eq_right h₂,max_eq_right h₃]

private theorem product_hi' {a b : Q} (ha : 0 ≤ a.hi) (ha' : a.lo ≤ a.hi)
    (hb : 0 ≤ b.lo) (hb' : b.lo ≤ b.hi) :
    (a.mul b).hi = Q.ceil (a.hi*b.hi) Q.scale := by
  have h₁ := mul_le_mul_of_nonneg_right ha' hb
  have h₂ := mul_le_mul_of_nonneg_right ha' (hb.trans hb')
  have h₃ := mul_le_mul_of_nonneg_left hb' ha
  simp only [Q.mul,max_eq_right h₃,max_eq_right (max_le (h₁.trans h₃) h₂)]

private theorem line_eq {w x : ℤ} {s o : Q} (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hs : s.lo ≤ s.hi) (ho : o.lo ≤ o.hi) :
    ((Q.exact w).mul ((s.mul (Q.exact x)).add o)).lo =
      w * (s.lo*x / Q.scale + o.lo) / Q.scale := by
  have h₁ := mul_le_mul_of_nonneg_right hs hx
  have h₂ : s.lo*x / Q.scale ≤ Q.ceil (s.hi*x) Q.scale := by
    apply Q.val_le.mp
    have hp : (0:ℤ) < Q.scale := Int.cast_pos.mp Q.scale_pos
    exact (Q.val_ediv_le hp).trans ((div_le_div_of_nonneg_right (Q.val_le.mpr h₁)
      Q.scale_pos.le).trans (Q.le_val_ceil hp))
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₂ ho) hw
  simp only [Q.mul,Q.exact,Q.add,min_self,max_self,min_eq_left h₁,max_eq_right h₁,
    min_eq_left h₃]

variable {d : Box} {b : Bin} {p : Params} {n : Node} {v : Values} {u : Row}

private theorem test_eq (hb : paramsOK d b p = true) (hr : rowOK d n v u = true) (B : ℤ) :
    accept d b (line d b) (v.coeff n) B = test p u B := by
  obtain ⟨_,hw,hw₀,hs,hs',ho,ho',ht,ht₀,ht',he,he₀,he'⟩ := of_decide_eq_true hb
  obtain ⟨hx,_,hx₀,hp,hp₀,hp',hn,hl,hl₀,hl',_⟩ := of_decide_eq_true hr
  rw [← hw] at hw₀
  rw [← hs] at hs'
  rw [← ho] at ho'
  rw [← ht] at ht'
  rw [← he] at he₀ he'
  rw [← hx] at hx₀
  rw [← hp] at hp₀ hp'
  rw [← hl] at hl'
  have h₁ := product_hi (a := theta b) (b := adjusted d n v) ht₀ ht' hp₀ hp'
  have h₂ := product_hi' (a := err d b) (b := v.late) he₀ he' hl₀ hl'
  have h₃ := line_eq (s := Fit.slope d b) (o := Fit.offset d b) hw₀ hx₀ hs' ho'
  have hf : (fee d b n v.prof v.neg v.late).hi =
      ((theta b).mul (adjusted d n v)).hi + -v.neg.lo + ((err d b).mul v.late).hi := by
    simp only [fee,Q.sub,Q.add,Q.neg,theta,adjusted,err]
  simp only [accept,Values.coeff,hf]
  rw [line,h₃,h₁,h₂,hw,hs,hx,ho,ht,hp,hn,he,hl]
  rfl

private theorem advance_eq (hb : paramsOK d b p = true) (hr : rowOK d n v u = true) (B : ℤ) :
    update d b n v.cost B = advance p u B := by
  have h := (of_decide_eq_true hb).1
  obtain ⟨hx,hy,_,_,_,_,_,_,_,_,hc⟩ := of_decide_eq_true hr
  simp only [update,credit,Q.mul,Q.exact,Q.div,min_self,advance,← hc,← hx,← hy,h]
  split
  · rfl
  · simp [show (0:ℤ) ≤ 5*Q.scale by decide]

variable {ns : List Node} {vs : List Values} {us : List Row}

private theorem sweep_eq (hp : paramsOK d b p = true) (hr : rowsOK d ns vs us = true)
    (s : ℤ × ℤ) : runPrepared d b s ns vs = sweep p s us := by
  induction ns generalizing vs us with
  | nil => cases vs <;> cases us <;> first | rfl | simp [rowsOK] at hr
  | cons n ns ih =>
    cases vs with
    | nil => simp [rowsOK] at hr
    | cons v vs =>
      cases us with
      | nil => simp [rowsOK] at hr
      | cons u us =>
        obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp hr
        obtain ⟨hx,hy,_⟩ := of_decide_eq_true h
        rw [runPrepared,sweep,ih hs]
        cases sweep p s us with
        | none => simp
        | some z =>
          obtain ⟨y,B⟩ := z
          simp only [Option.bind_eq_bind,Option.bind_some,test_eq hp h,hy,hx]
          have hh : update d b n (v.coeff n).C B = advance p u B := advance_eq hp h B
          rw [hh]

theorem checked {x B y C : ℤ} (hp : paramsOK d b p = true) (hr : rowsOK d ns vs us = true)
    (hs : passes p us x B y C = true) : chunkPrepared d b ns vs x B y C = true := by
  rw [chunkPrepared,sweep_eq hp hr]
  exact hs

end Sharp.Fixed.Cert.Fast
