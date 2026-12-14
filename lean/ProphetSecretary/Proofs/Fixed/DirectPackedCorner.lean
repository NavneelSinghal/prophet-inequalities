module

public import ProphetSecretary.Proofs.Fixed.DirectPackedBlock
public import ProphetSecretary.Proofs.Fixed.DirectBinProof
import all ProphetSecretary.Proofs.Fixed.DirectCertCorner

/-!
A rank block records one shifted target per lane. Append only adjacent blocks,
then apply the trapezoid rule over all ranks, including both endpoints. The
result has exactly the type required at each of the four corners by
`Direct.NatLoss.Ready.covers`.
-/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.PackedRank
open IID.Middle PackedOrder Table DirectCheck
set_option exponentiation.threshold 512

variable {g : Grid} {hg : g.ok = true} {l a q : ℤ} {w : Witness}
  {n k stride start : ℕ} {target extra : ℕ → ℕ}

def shape (g : Grid) (l a : ℤ) (w : Witness) (k stride : ℕ) :=
  decide (g.n = 2^k ∧ k ≤ 10 ∧ 2^k * stride = S ∧ 0 < stride ∧
    0 < w.m ∧ w.m ≤ 200 ∧ 0 < w.n ∧ w.n ≤ 1000 ∧
    2*(w.m:ℤ)*step w.m = Q.scale ∧
    0 < l ∧ l ≤ 65*10^38 ∧ 0 ≤ a ∧ a ≤ Q.scale)

def lanes (word : ℕ) := digit word 320

def bounded (n : ℕ) (target extra : ℕ → ℕ) :=
  (List.range n).all fun j => decide (target j ≤ 2*S ∧ extra j ≤ 2*S)

/-- The only rank-specific input beyond the packed bounds is the exact
correction. The proof of the time intervals does not inspect the samples. -/
theorem inputs (h : g.ok = true)
    (edge : ∀ i ≤ g.n, g.edge i = ↑(i*stride))
    (hs : shape g l a w k stride = true)
    (range : start + n ≤ w.n+1)
    (corr : ∀ j < n, (extra j:ℤ) = (correctionTerm (rates l w start j)).lo + Q.scale)
    (hb : bounded n target extra = true) :
    Inputs g l a w n k stride start target extra := by
  obtain ⟨size,bits,exactStep,positive,hm,hM,hn,hN,mid,hl,hL,ha,hA⟩ :=
    of_decide_eq_true hs
  refine ⟨h,size,bits,exactStep,positive,edge,hm,hM,hn,mid,?_,corr,?_⟩
  · intro j hj
    exact Sweep.timeOK hl hL ha hA hm hn mid hN (start+j) (by omega)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp hb j (List.mem_range.mpr hj))

def Segment (h : g.ok = true) (l a : ℤ) (w : Witness) (start n : ℕ) (f : ℕ → ℕ) :=
  ∀ i ≤ g.n, ∀ j < n, Lower h l a w start i j (f j)

/-- Each call uses the original packed words for the scan. Checking the two
packing equalities on the short arrays avoids unfolding them at every mark. -/
theorem segment (p : Inputs g l a w n k stride start target extra)
    {ds us vs ps qs : List ℕ} {t e : ℕ}
    (hd : Debits g g.n ds)
    (hu : Aligned n (rates l w start) us ps (streamTags Sweep.first l a w.m))
    (hv : Aligned n (rates l w start) vs qs (streamTags Sweep.second l a w.m))
    (ht : pack (2^320) n target = t) (he : pack (2^320) n extra = e)
    (hc : goodBlock n k stride w.m t e g.n ds ⟨0,0,us,ps⟩ ⟨0,0,vs,qs⟩ = true) :
    Segment p.grid l a w start n target := by
  rw [← ht,← he] at hc
  exact p.block hd hu hv hc

def join (n : ℕ) (f b : ℕ → ℕ) (i : ℕ) := if i < n then f i else b (i-n)

theorem Segment.append {m : ℕ} {f b : ℕ → ℕ}
    (h : Segment hg l a w start n f) (h' : Segment hg l a w (start+n) m b) :
    Segment hg l a w start (n+m) (join n f b) := by
  intro i hi j hj
  unfold join
  split
  · exact h i hi j (by assumption)
  · have hh := h' i hi (j-n) (by omega)
    unfold Lower at hh ⊢
    rw [show start+n+(j-n) = start+j by omega] at hh
    exact hh

def scoreOf (f : ℕ → ℕ) (j : ℕ) := (f j:ℤ) - Q.scale

def estimateOf (g : Grid) (l a : ℤ) (w : Witness) (f : ℕ → ℕ) :=
  let r := trapezoid (scoreOf f) w.n
  (base l a).add ((Q.exact l).mul ((r.sub (error g w.m)).sub (penalty l w.n)))

def finalOK (g : Grid) (l a q : ℤ) (w : Witness) (f : ℕ → ℕ) :=
  decide (0 < w.m ∧ 0 < w.n) && (Q.exact l).positive &&
  ((Q.exact l).mul (Q.exact a)).expOK && uOK l a Q.scale &&
  decide (q ≤ (estimateOf g l a w f).lo)

/-- All n+1 ranks must be present. The trapezoid is formed once, so an
interior endpoint is counted twice even when it lies at a block boundary. -/
theorem Segment.corner {f : ℕ → ℕ} (h : Segment hg l a w 0 (w.n+1) f)
    (ok : finalOK g l a q w f = true) :
    Corner (Q.val l) (Q.val a) (g.cells hg) (Q.val q) := by
  simp only [finalOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hm,hn⟩,hl⟩,he⟩,hu⟩,hq⟩ := ok
  refine ⟨w.m,w.n,fun j => Q.val (scoreOf f j),hm,hn,?_,(Q.val_le.mpr hq).trans ?_⟩
  · intro j hj i hi
    have hh := h i hi j (Nat.lt_succ_of_le hj)
    unfold Lower at hh
    rw [zero_add] at hh
    exact hh
  have ho : (Q.nat 1).Holds 1 := by simpa using Q.nat_holds 1
  have h₁ := ((((Q.exact_holds l).mul (Q.exact_holds a)).ex he).sub ho).div
    (Q.exact_holds l) hl
  have h₂ := uBox_sound hu
  rw [Q.val_scale] at h₂
  have hp := ((Q.exact_holds l).mul (Q.exact_holds l)).byNat (144*w.n^2) (by positivity)
  push_cast at hp
  rw [← sq] at hp
  exact (((((ho.sub cp_holds).mul h₁).add h₂).sub cp_holds).add
    ((Q.exact_holds l).mul (((trap_holds (scoreOf f) hn).sub (error_holds hg hm)).sub hp))).1

end Sharp.Fixed.Cert.Direct.PackedRank
