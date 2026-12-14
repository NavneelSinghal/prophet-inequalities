module

public import ProphetSecretary.Proofs.Fixed.CertData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

/-! Box and bin constants. All endpoints, including padded witness
values, are signed integers in units of Q.scale⁻¹. -/

variable {d : Box} {b : Bin} {l a z k : ℝ} {n : Node}

theorem zero_le_val {x : ℤ} (h : 0 ≤ x) : 0 ≤ Q.val x :=
  Q.val_zero ▸ Q.val_le.mpr h

theorem val_le_one {x : ℤ} (h : x ≤ Q.scale) : Q.val x ≤ 1 :=
  Q.val_scale ▸ Q.val_le.mpr h

theorem val_sub (x y : ℤ) : Q.val (x-y) = Q.val x - Q.val y := by
  simp only [sub_eq_add_neg,Q.val_add,Q.val_neg]

def margin : ℤ := 10^34
def half : ℤ := 5*10^39

theorem margin_val : Q.val margin = 0.000001 := by norm_num [margin,Q.val,Q.scale]
theorem half_val : Q.val half = 1/2 := by norm_num [half,Q.val,Q.scale]

theorem Box.q_mem (hd : (Q.exact (-d.l.hi)).expOK = true) (hq : 0 ≤ d.q) :
    Q.val d.q ∈ Icc 0 (exp (-(Q.val d.l.hi))) := by
  refine ⟨zero_le_val hq,?_⟩
  rw [← Q.val_neg]
  exact ((Q.exact_holds _).ex hd).1

def Bin.ok (b : Bin) (d : Box) : Bool :=
  (Q.exact (-b.k.hi)).expOK && (Q.exact b.p).positive && (b.k.sub d.l).expOK

theorem Bin.p_pos (h : b.ok d = true) : (Q.exact b.p).positive = true := by
  simp only [ok,Bool.and_eq_true] at h
  exact h.1.2

theorem Bin.p_upper (h : b.ok d = true) (hk : b.k.Holds k) : success k ≤ Q.val b.p := by
  simp only [ok,Bool.and_eq_true] at h
  unfold success p
  rw [val_sub,Q.val_scale]
  apply sub_le_sub le_rfl
  have he := ((Q.exact_holds _).ex h.1.1).1
  rw [Q.val_neg] at he
  exact he.trans (exp_le_exp.mpr (neg_le_neg hk.2))

def fee (d : Box) (b : Bin) (n : Node) (prof neg late : Q) : Q :=
  let θ := (Q.exact half).add (b.k.byNat 12)
  let extra := if half ≤ n.r then Q.exact 0 else (Q.exact d.l.hi).byNat 120
  let err := (Q.exact Q.scale).sub (b.k.sub d.l).ex
  ((θ.mul (prof.add extra)).sub neg).add (err.mul late)

theorem fee_sound (hd : d.ok = true) (hb : b.ok d = true)
    (hl : d.l.Holds l) (hk : b.k.Holds k) {prof neg late : Q}
    (h₁ : prof.Holds ((d.band hd).prof (n.cell d) n.bracket))
    (h₂ : neg.Holds ((d.band hd).neg (n.cell d)))
    (h₃ : late.Holds ((d.band hd).late (n.cell d))) :
    (fee d b n prof neg late).Holds
      (CheckMoment.charge (d.band hd) (n.cell d) n.bracket l k) := by
  have hθ : ((Q.exact half).add (b.k.byNat 12)).Holds (1/2+k/12) := by
    simpa only [half_val,Nat.cast_ofNat] using (Q.exact_holds half).add (hk.byNat 12 (by decide))
  have he : (if half ≤ n.r then Q.exact 0 else (Q.exact d.l.hi).byNat 120).Holds
      (if 1/2 ≤ Q.val n.r then 0 else Q.val d.l.hi/120) := by
    simp only [← half_val,Q.val_le]
    split
    · simpa only [Q.val_zero] using Q.exact_holds 0
    simpa only [Nat.cast_ofNat] using (Q.exact_holds d.l.hi).byNat 120 (by decide)
  have he' : ((Q.exact Q.scale).sub (b.k.sub d.l).ex).Holds (1-exp (k-l)) := by
    simp only [Bin.ok,Bool.and_eq_true] at hb
    simpa only [Q.val_scale] using (Q.exact_holds Q.scale).sub ((hk.sub hl).ex hb.2)
  exact ((hθ.mul (h₁.add he)).sub h₂).add (he'.mul h₃)

def credit (d : Box) (b : Bin) (n : Node) (cost : Q) : ℤ :=
  if n.y ≤ d.z.lo then
    min (5*Q.scale) ((Q.exact (max cost.lo 0)).div (Q.exact b.p)).lo
  else 0

def update (d : Box) (b : Bin) (n : Node) (cost : Q) (B : ℤ) :=
  B + ((Q.exact (n.y-n.x)).mul (Q.exact (credit d b n cost))).lo

def upperH (n : Node) := max n.ru' n.hu'

theorem credit_le (hd : d.ok = true) (hb : b.ok d = true) {cost : Q}
    (hc : cost.Holds (CheckMoment.cost (Q.val d.q) (Q.val d.a.lo) (Q.val n.ru')
      (Q.val (upperH n)))) :
    Q.val (credit d b n cost) ≤ CheckMoment.benefit (d.band hd) (n.cell d)
      (Q.val d.z.lo) (Q.val d.q) (Q.val b.p) (Q.val n.ru') (Q.val (upperH n)) := by
  unfold credit CheckMoment.benefit
  change _ ≤ if Q.val n.y ≤ Q.val d.z.lo then
    pos (CheckMoment.cost (Q.val d.q) (Q.val d.a.lo) (Q.val n.ru') (Q.val (upperH n))) /
      Q.val b.p else 0
  simp only [Q.val_le]
  split
  · rw [Q.val_min]
    apply (min_le_right _ _).trans
    have hh := (Q.exact_holds (max cost.lo 0)).div (Q.exact_holds b.p) (Bin.p_pos hb)
    have hp := (Q.exact_holds b.p).pos (Bin.p_pos hb)
    apply hh.1.trans
    rw [Q.val_max,Q.val_zero]
    exact div_le_div_of_nonneg_right (max_le_max hc.1 le_rfl) hp.le
  exact Q.val_zero.le

theorem update_le (hd : d.ok = true) (hb : b.ok d = true) {cost : Q}
    (hc : cost.Holds (CheckMoment.cost (Q.val d.q) (Q.val d.a.lo) (Q.val n.ru')
      (Q.val (upperH n)))) (hw : n.x ≤ n.y) (B : ℤ) :
    Q.val (update d b n cost B) ≤ Q.val B +
      (Q.val n.y-Q.val n.x)*CheckMoment.benefit (d.band hd) (n.cell d)
        (Q.val d.z.lo) (Q.val d.q) (Q.val b.p) (Q.val n.ru') (Q.val (upperH n)) := by
  rw [update,Q.val_add]
  apply add_le_add le_rfl
  apply ((Q.exact_holds _).mul (Q.exact_holds _)).1.trans
  rw [val_sub]
  exact mul_le_mul_of_nonneg_left (credit_le hd hb hc) (sub_nonneg.mpr (Q.val_le.mpr hw))

end Sharp.Fixed.Cert
