module

public import ProphetSecretary.Proofs.Windows.StripTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vertical interpolation for the sparse window DP. The total debit
control already includes both the block length s and the factor 1−x.
This keeps all four inequalities linear in the Bernstein controls. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.StripDP

structure Fee where
  first : ℝ
  last : ℝ
  cost : ℝ
  credit : ℝ

def Fee.blend (u : ℝ) (p q r : Fee) : Fee where
  first := quad u p.first q.first r.first
  last := quad u p.last q.last r.last
  cost := quad u p.cost q.cost r.cost
  credit := quad u p.credit q.credit r.credit

/-- B is the largest earlier weight on the block. The first two inequalities
control the affine charge at the first and last cells. The last two bound the
full block's change of potential at the two incoming means x and 1. -/
structure Check (s B x : ℝ) (p : Column) (c : Fee) : Prop where
  first : (s-1)*p.curv ≤ s*(c.cost-s*c.first)
  last : -(s-1)*p.curv ≤ s*(c.cost-s*c.last)
  low : p.tail+c.cost ≤ p.top
  high : p.tail+c.cost+B*((1-x)*p.f-(1-x)*p.g-c.credit) ≤ p.top

variable {s B x y z u w : ℝ} {p q r h : Column} {c d e : Fee}

theorem Check.interpolate (hp : Check s B x p c) (hq : Check s B y q d)
    (hr : Check s B z r e) (hu : u ∈ Icc (0:ℝ) 1) (hm : Spatial x y z u w p q r h) :
    Check s B w h (Fee.blend u c d e) := by
  constructor
  · have H := quad_nonneg hu (sub_nonneg.mpr hp.first) (sub_nonneg.mpr hq.first)
      (sub_nonneg.mpr hr.first)
    rw [hm.curv]
    simp only [Fee.blend,quad] at H ⊢
    linarith only [H]
  · have H := quad_nonneg hu (sub_nonneg.mpr hp.last) (sub_nonneg.mpr hq.last)
      (sub_nonneg.mpr hr.last)
    rw [hm.curv]
    simp only [Fee.blend,quad] at H ⊢
    linarith only [H]
  · have H := quad_nonneg hu (sub_nonneg.mpr hp.low) (sub_nonneg.mpr hq.low)
      (sub_nonneg.mpr hr.low)
    rw [hm.top,hm.tail]
    simp only [Fee.blend,quad] at H ⊢
    linarith only [H]
  · have H := quad_nonneg hu (sub_nonneg.mpr hp.high) (sub_nonneg.mpr hq.high)
      (sub_nonneg.mpr hr.high)
    rw [hm.top,hm.tail,hm.f,hm.g]
    simp only [Fee.blend,quad] at H ⊢
    linarith only [H]

/-- At offset k in a block of length s, t=(s−k)/s and t'=(s−k−1)/s.
The charge line runs from k=0 to k=s−1. For a single cell either
endpoint bound works. -/
structure Position (s t t' v : ℝ) : Prop where
  pos : 0 < s
  unit : v ∈ Icc (0:ℝ) 1
  step : s*(t-t') = 1
  index : s*(1-t) = (s-1)*v

variable {t t' v : ℝ}

theorem Position.amount (ht : Position s t t' v) (p : Column) :
    s*(p.amount t-p.amount t') = p.top-p.tail+(1-t-t')*p.curv := by
  have he := congrArg (fun w => w*(p.top-p.tail+(1-t-t')*p.curv)) ht.step
  simp only [Column.amount,line]
  linarith only [he]

theorem Position.factor (ht : Position s t t' v) (p : Column) :
    s*(p.factor t-p.factor t') = p.f-p.g := by
  have he := congrArg (fun w => w*(p.f-p.g)) ht.step
  simp only [Column.factor,line]
  linarith only [he]

theorem Check.cost (hc : Check s B x p c) (ht : Position s t t' v)
    {charge : ℝ} (h : charge ≤ line v c.first c.last) :
    s*charge ≤ c.cost+(1-t-t')*p.curv := by
  have h0 := line_nonneg ht.unit (sub_nonneg.mpr hc.first) (sub_nonneg.mpr hc.last)
  have he : s*(1-t-t')=(s-1)*(2*v-1) := by linarith only [ht.step,ht.index]
  refine (mul_le_mul_of_nonneg_left h ht.pos.le).trans ?_
  apply le_of_mul_le_mul_left _ ht.pos
  unfold line at h0 ⊢
  linarith only [h0,congrArg (fun w => w*p.curv) he]

theorem Check.between (hc : Check s B x p c) {b : ℝ} (hb : b ∈ Icc 0 B) :
    p.tail+c.cost+b*((1-x)*p.f-(1-x)*p.g-c.credit) ≤ p.top := by
  rcases le_total 0 ((1-x)*p.f-(1-x)*p.g-c.credit) with h|h
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb.2 h)).trans hc.high
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb.1 h)).trans hc.low

variable {a : Test} {A F : Table} {D : Bool} {i j : ℕ}

/-- The values at the endpoints of this time cell agree with the
interpolated column, and the charge and debit are bounded in the required
directions. Only the maximum earlier weight is used in this step. -/
structure Cell (a : Test) (D : Bool) (A F : Table) (i j : ℕ)
    (s B t t' v : ℝ) (p : Column) (c : Fee) : Prop where
  pos : Position s t t' v
  weight : a.earlier i ∈ Icc 0 B
  charge : a.charge D i j ≤ line v c.first c.last
  debit : c.credit ≤ s*(1-a.u j)*a.debit i j
  amount : A i j = p.amount t
  amount' : A (i+1) j = p.amount t'
  factor : F i j = p.factor t
  factor' : F (i+1) j = p.factor t'

theorem Cell.vertical (h : Cell a D A F i j s B t t' v p c)
    (hc : Check s B (a.u j) p c) : Vertical a D A F i j := by
  have hg := hc.cost h.pos h.charge
  have he := h.pos.amount p
  have hs := h.pos.pos
  unfold Vertical
  rw [h.amount,h.amount',h.factor,h.factor']
  constructor
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hc.low,hg,he]
  · have hf := congrArg (fun w => a.earlier i*(1-a.u j)*w) (h.pos.factor p)
    have hd := mul_le_mul_of_nonneg_left h.debit h.weight.1
    apply le_of_mul_le_mul_left _ hs
    linarith only [hc.between h.weight,hg,he,hf,hd]

end Sharp.Windows.StripDP
