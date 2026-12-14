module

public import ProphetSecretary.Proofs.Fixed.CertData
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Lower bound for the tangent weight in fixed/raised.cpp. The average
of exp over [0,k] is at least its average over [0,k₀], where k₀ is the
left endpoint. The zero endpoint uses the limiting average 1. -/
@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert.Fit
open IID.Middle
variable {d : Box} {b : Bin} {l a z k x y : ℝ} {u v : Q}

def one := Q.nat 1
theorem hOne : one.Holds 1 := by simpa [one] using Q.nat_holds 1

def two := Q.nat 2
theorem hTwo : two.Holds 2 := by norm_num [two,Q.nat,Q.exact,Q.Holds,Q.val,Q.scale]

theorem half (hx : u.Holds x) : (u.byNat 2).Holds (x/2) := by
  simpa only [Nat.cast_ofNat] using hx.byNat 2 (by decide)

def low (u v : Q) : Q := ⟨min u.lo v.lo,min u.hi v.hi⟩
theorem hLow (hx : u.Holds x) (hy : v.Holds y) : (low u v).Holds (min x y) := by
  simp only [low,Q.Holds,Q.val_min]
  exact ⟨min_le_min hx.1 hy.1,min_le_min hx.2 hy.2⟩

def high (u v : Q) : Q := ⟨max u.lo v.lo,max u.hi v.hi⟩
theorem hHigh (hx : u.Holds x) (hy : v.Holds y) : (high u v).Holds (max x y) := by
  simp only [high,Q.Holds,Q.val_max]
  exact ⟨max_le_max hx.1 hy.1,max_le_max hx.2 hy.2⟩

def average (b : Bin) : Q :=
  let v := Q.exact b.k.lo
  if 0 < b.k.lo then (v.ex.sub one).div v else one

private theorem average_le (hk : b.k.Holds k) (hp : 0 < k)
    (he : (Q.exact b.k.lo).expOK = true) : Q.val (average b).lo ≤ odds k/k := by
  let t := Q.val b.k.lo
  unfold average
  dsimp only
  split
  · rename_i h
    have ht : 0 < t := by unfold t; rw [← Q.val_zero,Q.val_lt]; exact h
    have hd : (Q.exact b.k.lo).positive = true := decide_eq_true h
    have ha := (((Q.exact_holds b.k.lo).ex he).sub hOne).div (Q.exact_holds b.k.lo) hd
    refine ha.1.trans ?_
    have hw := div_le_one_of_le₀ hk.1 hp.le
    have hm := convexOn_exp.2 (mem_univ k) (mem_univ (0:ℝ))
      (div_nonneg ht.le hp.le) (sub_nonneg.mpr hw) (add_sub_cancel _ _)
    change exp (t/k*k+(1-t/k)*0) ≤ t/k*exp k + (1-t/k)*exp 0 at hm
    rw [mul_zero,add_zero,div_mul_cancel₀ _ hp.ne',exp_zero] at hm
    change (exp t-1)/t ≤ (exp k-1)/k
    rw [div_le_div_iff₀ ht hp]
    field_simp at hm
    linarith only [hm]
  exact hOne.1.trans ((le_div_iff₀ hp).mpr (by unfold odds; linarith [add_one_le_exp k]))

def den (d : Box) (b : Bin) : Q := one.add ((one.sub d.a).mul (b.k.ex.sub one))
def variance (n : ℤ) := (Q.exact n).mul (one.sub (Q.exact n))
def varLower (d : Box) (b : Bin) :=
  low (variance (d.a.div (den d b)).lo) (variance d.a.hi)

private theorem var_le {p q : ℤ} (h : x ∈ Icc (Q.val p) (Q.val q)) :
    Q.val (low (variance p) (variance q)).lo ≤ x*(1-x) := by
  have hv := hLow ((Q.exact_holds p).mul (hOne.sub (Q.exact_holds p)))
    ((Q.exact_holds q).mul (hOne.sub (Q.exact_holds q)))
  refine hv.1.trans ?_
  rcases le_total (Q.val p+x) 1 with hp|hp
  · apply min_le_of_left_le
    linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hp)]
  apply min_le_of_right_le
  have hh : 1 ≤ x+Q.val q := by linarith only [hp,h.1,h.2]
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hh)]

def weight (d : Box) (b : Bin) : ℤ :=
  ((((Q.exact d.q).mul (Q.exact (varLower d b).lo)).mul ((Q.exact (average b).lo).mul b.k.ex)).byNat 2).lo

def weightOK (d : Box) (b : Bin) : Bool :=
  (Q.exact (-d.l.hi)).expOK && b.k.expOK && (Q.exact b.k.lo).expOK &&
  (den d b).positive && decide (0 ≤ d.q ∧ 0 ≤ (varLower d b).lo ∧
    0 ≤ (average b).lo ∧ 0 ≤ weight d b)


theorem val_nonneg {n : ℤ} (h : 0 ≤ n) : 0 ≤ Q.val n := by
  rw [← Q.val_zero,Q.val_le]
  exact h

theorem weight_mem_of_unit (ht : weightOK d b = true) (hl : d.l.Holds l) (ha : d.a.Holds a)
    (hk : b.k.Holds k) (hr : a ∈ Icc (0:ℝ) 1) (hp : 0 < k) :
    Q.val (weight d b) ∈ Icc 0 (astar l a k) := by
  simp only [weightOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨he,hk'⟩,he'⟩,hd⟩,hq,hv,ht,hw⟩ := ht
  refine ⟨val_nonneg hw,?_⟩
  let t := a/(1+(1-a)*odds k)
  have he₁ := hk.ex hk'
  have he₂ := hOne.add ((hOne.sub ha).mul (he₁.sub hOne))
  have ho : 0 < odds k := sub_pos.mpr (one_lt_exp_iff.mpr hp)
  have ha₀ : 0 ≤ a := hr.1
  have ha₁ : 0 ≤ 1-a := sub_nonneg.mpr hr.2
  have hta : t ≤ a := div_le_self ha₀ (le_add_of_nonneg_right (mul_nonneg ha₁ ho.le))
  have hut : Q.val (d.a.div (den d b)).lo ≤ t := (ha.div he₂ hd).1
  have hv' : Q.val (varLower d b).lo ≤ min (t*(1-t)) (a*(1-a)) :=
    le_min (var_le ⟨hut,hta.trans ha.2⟩) (var_le ⟨hut.trans hta,ha.2⟩)
  have hq' : Q.val d.q ≤ exp (-l) :=
    ((Q.exact_holds _).ex he).1.trans (exp_le_exp.mpr (by rw [Q.val_neg]; exact neg_le_neg hl.2))
  have hup := half (((Q.exact_holds d.q).mul (Q.exact_holds (varLower d b).lo)).mul
    ((Q.exact_holds (average b).lo).mul he₁))
  refine hup.1.trans ?_
  have hdiv : success k * exp k = odds k := by
    rw [success,sub_mul,one_mul,exp_neg,inv_mul_cancel₀ (exp_pos k).ne',odds]
  have hh : 0 < success k := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  have hid : astar l a k =
      exp (-l) * min (t*(1-t)) (a*(1-a)) * (odds k/k * exp k) / 2 := by
    unfold astar
    change exp (-l)*odds k^2/(2*success k*k) * min (t*(1-t)) (a*(1-a)) = _
    rw [show odds k^2 = odds k * (success k * exp k) by rw [hdiv,sq]]
    field_simp
  rw [hid]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hq' hv' (val_nonneg hv) (exp_pos _).le)
      (mul_le_mul_of_nonneg_right (average_le hk hp he') (exp_pos k).le)
      (mul_nonneg (val_nonneg ht) (exp_pos k).le)
      (mul_nonneg (exp_pos _).le ((val_nonneg hv).trans hv'))) zero_le_two

theorem weight_mem (ht : weightOK d b = true) (hl : d.l.Holds l) (ha : d.a.Holds a)
    (hk : b.k.Holds k) (hr : centralRange l a) (hp : 0 < k) :
    Q.val (weight d b) ∈ Icc 0 (astar l a k) :=
  weight_mem_of_unit ht hl ha hk ⟨by linarith only [hr.2.1],by linarith only [hr.2.2]⟩ hp

end Sharp.Fixed.Cert.Fit
