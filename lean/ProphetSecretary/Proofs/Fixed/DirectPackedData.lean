module

public import ProphetSecretary.Proofs.Fixed.DirectPackedCorner

/-!
Numerical inputs for the packed checker.

* Once per grid, supply endpoint debits in descending index order, including
  both endpoints. `debitOK` compares them directly to `Grid.edgeLoss`.
* Once per rate, time count and rank block, supply the two weight streams
  and the shifted correction word. The streams start at the last midpoint.
  Every word holds one unsigned 320-bit field per rank, lowest rank first.
  `weightsOK` and `correctionOK` are independent of the cutoff and grid.
* Once per rate, cutoff and time count, supply the two clipped price streams
  in that same order. `pricesOK` is independent of the rank block and grid.
* For each corner and block, supply the shifted target word. The shifts
  on targets and corrections are both +10^40. The final estimate uses the
  actual grid width. All blocks together must cover 0 through w.n.
-/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.PackedRank
open IID.Middle PackedOrder Table Sweep
set_option exponentiation.threshold 512

def debitOK (g : Grid) : ℕ → List ℕ → Bool
  | 0,[d] => decide (g.edgeLoss 0 = d ∧ d ≤ S)
  | i+1,d::ds => decide (g.edgeLoss (i+1) = d ∧ d ≤ S) && debitOK g i ds
  | _,_ => false

variable {g : Grid} {l a : ℤ} {w : Witness} {n start i : ℕ}
  {ds us vs ps qs : List ℕ} {ρ : ℕ → Q}

theorem debits (h : debitOK g i ds = true) : Debits g i ds := by
  induction i generalizing ds with
  | zero =>
    match ds with
    | [d] =>
      have hd := of_decide_eq_true (show decide (g.edgeLoss 0 = d ∧ d ≤ S) = true from h)
      exact .zero hd.1 hd.2
    | [] | _::_::_ => contradiction
  | succ i ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [debitOK,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .succ h.1.1 h.1.2 (ih h.2)

def stamps (m : ℕ) := ((List.range m).map (stamp m)).reverse

def correctionOK (n : ℕ) (ρ : ℕ → Q) (e : ℕ) :=
  (List.range n).all fun j => decide ((lanes e j:ℤ) =
    (cp.mul ((Q.exact Q.scale).sub (Fast.ex (ρ j).neg))).lo + Q.scale)

theorem corrections {e : ℕ} (h : correctionOK n ρ e = true) :
    ∀ j < n, (lanes e j:ℤ) = (correctionTerm (ρ j)).lo + Q.scale := by
  intro j hj
  rw [correctionTerm,Fast.ex_eq]
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

def priceTest : {f : ℤ → ℤ → ℤ → ℕ → ℕ → Bool // ∀ l a t u v, f l a t u v =
    decide (u ≤ S ∧ (u:ℤ) ≤ max 0 (Sweep.first l a t).y ∧
      v ≤ S ∧ (v:ℤ) ≤ max 0 (second l a t).y)} := by
  refine' ⟨_,?_⟩
  swap
  intro l a t u v
  simp only [Sweep.first,second,uBox,vBox,Fast.ex_eq]
  rfl

def pricesOK (l a : ℤ) : List ℤ → List ℕ → List ℕ → Bool
  | [],[],[] => true
  | t::ts,u::us,v::vs => priceTest.val l a t u v && pricesOK l a ts us vs
  | _,_,_ => false

def fits (n p : ℕ) := slice p 0 320 n == p

theorem packed {p : ℕ} (h : fits n p = true) : pack (2^320) n (lanes p) = p := by
  simpa only [fits,beq_iff_eq,slice_eq,zero_add,lanes] using h

def weightsOK (n : ℕ) (ρ : ℕ → Q) : List ℤ → List ℕ → List ℕ → Bool
  | [],[],[] => true
  | t::ts,p::ps,q::qs =>
    fits n p && fits n q &&
    ((List.range n).all fun j =>
      let z := Fast.ex (wt (ρ j) t)
      decide (lanes p j ≤ S ∧ (lanes p j:ℤ) ≤ max 0 (z.mul (Q.exact t)).lo ∧
        lanes q j ≤ S ∧ (lanes q j:ℤ) ≤ max 0 (z.mul (Q.exact (Q.scale-t))).lo)) &&
    weightsOK n ρ ts ps qs
  | _,_,_ => false

theorem aligned {ts : List ℤ} (hy : pricesOK l a ts us vs = true)
    (hw : weightsOK n ρ ts ps qs = true) :
    Aligned n ρ us ps (ts.map (Sweep.first l a)) ∧ Aligned n ρ vs qs (ts.map (second l a)) := by
  induction ts generalizing us vs ps qs with
  | nil =>
    cases us <;> cases vs <;> cases ps <;> cases qs <;> try contradiction
    exact ⟨.nil,.nil⟩
  | cons t ts ih =>
    obtain _|⟨u,us⟩ := us <;> [contradiction; skip]
    obtain _|⟨v,vs⟩ := vs <;> [contradiction; skip]
    obtain _|⟨p,ps⟩ := ps <;> [contradiction; skip]
    obtain _|⟨q,qs⟩ := qs <;> [contradiction; skip]
    simp only [pricesOK,priceTest.property,Bool.and_eq_true,decide_eq_true_eq] at hy
    simp only [weightsOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hw
    obtain ⟨hs,ht⟩ := ih hy.2 hw.2
    rw [← packed hw.1.1.1, ← packed hw.1.1.2]
    refine ⟨.cons hy.1.1 hy.1.2.1 ?_ hs,.cons hy.1.2.2.1 hy.1.2.2.2 ?_ ht⟩
    · intro j hj
      simp only [Tag.probe,Sweep.first,Fast.ex_eq]
      exact ⟨(hw.1.2 j hj).1,(hw.1.2 j hj).2.1⟩
    · intro j hj
      simp only [Tag.probe,second,Fast.ex_eq]
      exact (hw.1.2 j hj).2.2

variable {k stride t e : ℕ}

def scan (g : Grid) (w : Witness) (n k stride t e : ℕ) (ds us vs ps qs : List ℕ) :=
  fits n t && fits n e && bounded n (lanes t) (lanes e) &&
    goodBlock n k stride w.m t e g.n ds ⟨0,0,us,ps⟩ ⟨0,0,vs,qs⟩

theorem checkedSegment (h : g.ok = true)
    (edge : ∀ i ≤ g.n, g.edge i = ↑(i*stride))
    (hs : shape g l a w k stride = true)
    (range : start + n ≤ w.n+1)
    (hd : debitOK g g.n ds = true)
    (hy : pricesOK l a (stamps w.m) us vs = true)
    (hw : weightsOK n (rates l w start) (stamps w.m) ps qs = true)
    (he : correctionOK n (rates l w start) e = true)
    (hc : scan g w n k stride t e ds us vs ps qs = true) :
    Segment h l a w start n (lanes t) := by
  obtain ⟨hu,hv⟩ := aligned hy hw
  simp only [scan,Bool.and_eq_true] at hc
  exact segment (inputs h edge hs range (corrections he) hc.1.2)
    (debits hd) hu hv (packed hc.1.1.1) (packed hc.1.1.2) hc.2

end Sharp.Fixed.Cert.Direct.PackedRank
