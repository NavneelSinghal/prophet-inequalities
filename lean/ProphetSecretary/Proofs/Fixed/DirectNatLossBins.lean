module

public import ProphetSecretary.Proofs.Fixed.DirectNatLoss
public import ProphetSecretary.Proofs.Fixed.DirectCert
public import ProphetSecretary.Proofs.Fixed.CertFastExp

/-! Check the six packed fields and interval order once per rate bin.
The pointwise loss comparisons then use only the packed bin and cell words.
The lists of actual bins and words must end at the same time. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.NatLoss
open IID.Middle

def coefficientsOK (d : Box) (b : Bin) (r : Nat) : Bool :=
  let s := Coeff.slope d b
  let o := Coeff.offset d b
  let t := theta b
  let e := err d b
  decide (b.p = fieldAt r 0 ∧ Fit.weight d b = fieldAt r 144 ∧
    s.lo = fieldAt r 288 ∧ o.lo + Q.scale = fieldAt r 432 ∧
    t.hi = fieldAt r 576 ∧ e.hi = fieldAt r 720 ∧
    (0 ≤ t.lo ∧ t.lo ≤ t.hi) ∧ e.lo ≤ e.hi ∧ s.lo ≤ s.hi ∧ o.lo ≤ o.hi)

theorem coefficients {d : Box} {b : Bin} {r : Nat} (h : coefficientsOK d b r = true) :
    BinReady d b r := by
  unfold coefficientsOK at h
  dsimp only at h
  obtain ⟨hp, hw, hs, ho, ht, he, ht', he', hs', ho'⟩ := of_decide_eq_true h
  exact ⟨hp, hw, hs, ho, ht, he, ht', he', hs', ho'⟩

def validBin (d : Box) (b : Bin) (r : Nat) : Bool :=
  (b.ok d && tangentOK d b) && coefficientsOK d b r

/-- Specialize the signed exponential recurrence in the entire bin predicate.
The equality lets the proof use the original predicates without evaluating
them a second time. -/
def fastBin : {f : Box → Bin → Nat → Bool // ∀ d b r, validBin d b r = f d b r} := by
  refine' ⟨_,?_⟩
  swap
  intro d b r
  simp only [validBin, Bin.ok, tangentOK, directCapOK, capOK, Fit.weightOK, Coeff.ok,
    coefficientsOK, Bin.p, Fit.weight, Fit.varLower, Fit.den, Fit.average, Box.q,
    Coeff.slope, Coeff.offset, Coeff.adjustment, Fit.sig, Box.H, Box.G, Cap.floor,
    Cap.U, Cap.point, Cap.denom, err, Fast.ex_eq]
  rfl

def checkBins (d : Box) : List Bin → List Nat → Bool
  | [], [] => true
  | b::bs, r::rs => fastBin.val d b r && checkBins d bs rs
  | _, _ => false

variable {d : Box} {b : Bin} {r : Nat} {bs bs' : List Bin} {rs rs' cs : List Nat}

theorem bin_sound (h : fastBin.val d b r = true) :
    (b.ok d && tangentOK d b) = true ∧ BinReady d b r := by
  obtain ⟨ht, hp⟩ := Bool.and_eq_true_iff.mp
    (show validBin d b r = true from (fastBin.property d b r).trans h)
  exact ⟨ht, coefficients hp⟩

/-- Independently checked sublists may be joined without repeating any tests. -/
theorem checkBins_append (h : checkBins d bs rs = true) (h' : checkBins d bs' rs' = true) :
    checkBins d (bs ++ bs') (rs ++ rs') = true := by
  induction bs generalizing rs with
  | nil =>
    cases rs with
    | nil => exact h'
    | cons => contradiction
  | cons b bs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [checkBins, Bool.and_eq_true] at h
      simp only [List.cons_append, checkBins, h.1, ih h.2, Bool.and_self]

theorem checked (h : checkBins d bs rs = true) (hb : b ∈ bs) :
    (b.ok d && tangentOK d b) = true ∧ ∃ r ∈ rs, BinReady d b r := by
  induction bs generalizing rs with
  | nil => simp at hb
  | cons b' bs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [checkBins, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hm
      · obtain ⟨ht, hr⟩ := bin_sound h.1
        exact ⟨ht, r, List.mem_cons_self .., hr⟩
      · obtain ⟨ht, s, hs, hr⟩ := ih h.2 hm
        exact ⟨ht, s, List.mem_cons_of_mem _ hs, hr⟩

theorem rows {g : Grid} (h : checkBins d bs rs = true)
    (hc : ∀ i < g.n, ∃ c ∈ cs, CellReady d (g.get i) c)
    (ht : rs.all (testRow cs) = true) :
    bs.all (fun b => b.ok d && tangentOK d b && rowOK d g b (line d b)) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨hv, r, hm, hr⟩ := checked h hb
  exact Bool.and_eq_true_iff.mpr ⟨hv, row_of_test hr hc (List.all_eq_true.mp ht r hm)⟩

theorem finish {u : Leaf}
    (hd : u.d.ok = true) (hg : u.grid.ok = true) (he : entriesOK u.d u.grid = true)
    (hcover : cover u.d.l.hi 0 u.bins = true) (h : checkBins u.d u.bins rs = true)
    (hc : ∀ i < u.grid.n, ∃ c ∈ cs, CellReady u.d (u.grid.get i) c)
    (ht : rs.all (testRow cs) = true) (hw : cornersOK u.d u.grid u.q u.witness = true) :
    u.check = true := by
  rw [Leaf.check, hd, hg, he, hcover, rows h hc ht, hw]
  rfl

end Sharp.Fixed.Cert.Direct.NatLoss
