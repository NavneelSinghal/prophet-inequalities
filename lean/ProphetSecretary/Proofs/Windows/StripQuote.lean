module

public import ProphetSecretary.Proofs.Windows.StripJumpTable
public import ProphetSecretary.Proofs.Windows.StripPackedPrice

/-! A common price table per input row and two signed price lines per strip.
All time and probability bounds are inclusive. -/
@[expose] public section
open Set
namespace Sharp.Windows.Strip
open TimeHinge StripDP

structure PriceBook where
  areas : Endpoint.Sums
  jumps : TimeHinge.Table
  slopes : ℕ

namespace PriceBook

def step (s : PriceBook) (p : Input) (i : ℕ) :=
  s.areas.step p i && PackedPrice.cellOK p s.slopes i &&
  stepOK s.jumps.P.w (fun j => plus p (.inl j)) i &&
  stepOK s.jumps.D.w (fun j => mass p (.inl j)) i &&
  stepOK s.jumps.N.w (fun j => loss p (.inl j)) i

def piece (s : PriceBook) (p : Input) (i : ℕ) :=
  stepOK s.jumps.P.v (fun j => plus p (.inr j)) i &&
  stepOK s.jumps.D.v (fun j => mass p (.inr j)) i &&
  stepOK s.jumps.N.v (fun j => loss p (.inr j)) i

def start (s : PriceBook) := decide (
  (s.areas.D 0 = 0 ∧ s.areas.sig 0 = 0 ∧ s.areas.partialV 0 = 0) ∧
  (s.jumps.P.w 0 = 0 ∧ s.jumps.P.v 0 = 0) ∧
  (s.jumps.D.w 0 = 0 ∧ s.jumps.D.v 0 = 0) ∧
  (s.jumps.N.w 0 = 0 ∧ s.jumps.N.v 0 = 0))

structure Valid (s : PriceBook) (p : Input) : Prop where
  areas : s.areas.Valid p
  jumps : s.jumps.Valid p
  cells : ∀ i < 4000, PackedPrice.cellOK p s.slopes i = true

theorem valid {s : PriceBook} {p : Input} (hz : s.start = true)
    (hw : Span (s.step p) 0 4000) (hv : Span (s.piece p) 0 22) : s.Valid p := by
  obtain ⟨ha,hp,hd,hn⟩ := of_decide_eq_true hz
  simp only [Span,step,piece,Bool.and_eq_true] at hw hv
  have w i hi := hw i (Nat.zero_le i) hi
  have v i hi := hv i (Nat.zero_le i) hi
  exact ⟨⟨ha,fun i hi => (w i hi).1.1.1.1⟩,
    ⟨⟨hp,fun i hi => (w i hi).1.1.2,fun i hi => (v i hi).1.1⟩,
     ⟨hd,fun i hi => (w i hi).1.2,fun i hi => (v i hi).1.2⟩,
     ⟨hn,fun i hi => (w i hi).2,fun i hi => (v i hi).2⟩⟩,
    fun i hi => (w i hi).1.1.1.2⟩

end PriceBook

structure PricePair where
  low : ℕ
  left : Quote
  right : Quote

namespace PricePair

def check (q : PricePair) (p : Input) (s : PriceBook) (a h l r : ℕ) :=
  PackedPrice.check s.slopes q.low a h l r &&
  q.left.check p s.areas s.jumps a h l &&
  q.right.check p s.areas s.jumps a h r

noncomputable def middle (q : PricePair) (a l r : ℕ) :=
  q.left.ends.middle q.right.ends (PackedPrice.correction q.low a l r)

theorem charge {s : PriceBook} {p : Input} {row : Row} {q : PricePair}
    {a h l r i j : ℕ} {u v : ℝ} {D : Bool} (mesh : (p.full row).valid)
    (valid : s.Valid p) (ok : q.check p s a h l r = true)
    (ha : a ≤ i) (hh : i ≤ h) (hj : 0 < j)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : (p.full row).u j = line u (PackedPrice.prob l) (PackedPrice.prob r))
    (ht : tick i = line v (tick a) (tick h))
    {k₀ k₁ k₂ : Ends} {c d e : Fee}
    (hk : term (p.full row) D i j ≤ surface u v k₀ k₁ k₂)
    (hc : Pays c k₀ q.left.ends) (hd : Pays d k₁ (q.middle a l r)) (he : Pays e k₂ q.right.ends) :
    (p.full row).charge D i j ≤ line v (Fee.blend u c d e).first (Fee.blend u c d e).last := by
  simp only [check,Bool.and_eq_true] at ok
  have hp := Quote.sound mesh valid.jumps valid.areas ok.1.2 ha hh ht hv
  have hq := Quote.sound mesh valid.jumps valid.areas ok.2 ha hh ht hv
  have hb := ok.1.1
  simp only [PackedPrice.check,Bool.and_eq_true,decide_eq_true_eq] at hb
  have hi : i < (p.full row).m := hh.trans_lt hb.1.2.1
  have htime : (p.full row).t i = tick i := by
    change (i:ℝ)/((4000:ℕ):ℝ) = _
    norm_num [tick]
  rw [← htime] at hp hq
  refine PackedPrice.charge mesh valid.cells ok.1.1 hi hj ?_ ?_ hu hv hw hp hq hk hc hd he
  · rw [htime]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (by norm_num)
  · rw [htime]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by norm_num)

end PricePair
end Sharp.Windows.Strip
