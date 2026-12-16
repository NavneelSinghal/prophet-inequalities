module

public import ProphetSecretary.Proofs.Fixed.RaisedCheck
public import ProphetSecretary.Proofs.Fixed.Lengths
import all ProphetSecretary.Proofs.Fixed.Lengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two moments for the raised-mark comparison. If r is below a, the
positive part vanishes between r and a. The next interval, where the
length equals the distinguished clock, is empty if h is also below a. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set intervalIntegral
open scoped Classical
namespace Sharp.Fixed.CheckMoment
open Loss
variable {l a x q r h : ℝ}

def length (r h a : ℝ) :=
  if h < a then r^2/2 + (1-a)*h else r^2/2 + (1-a)*h - (h-a)^2/2

def halfsq (r h a : ℝ) :=
  if h < a then r^3/6 + (1-a)*h^2/2
  else (r^3-pos (r-a)^3+h^3-(max r a)^3)/6 + (pos (r-a)*r^2+(1-h)*h^2)/2

def cost (q a r h : ℝ) := 0.72*q - length r h a + (1-q)*halfsq r h a

private theorem early_moment (ha : a ∈ unit) (hr : 0 ≤ r) (hra : r ≤ a)
    (hrh : r ≤ h) (hh : h ≤ 1) (n : ℕ) (hn : n ≠ 0) :
    IntervalIntegrable (fun t => Param.len a r h t ^ n) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, Param.len a r h t ^ n) =
      r^(n+1)/((n:ℝ)+1) + ((max a h)^(n+1)-a^(n+1))/((n:ℝ)+1) +
        (1-max a h)*h^n := by
  let f := fun t => Param.len a r h t ^ n
  obtain ⟨i₀,e₀⟩ := Param.piece (f := f) (g := fun t => (r-t)^n) hr
    ((continuous_const.sub continuous_id).pow n) (fun t ht => by
      simp [f,Param.len,ht.2.trans hra,pos,max_eq_left (sub_nonneg.mpr ht.2)])
  obtain ⟨i₁,e₁⟩ := Param.piece (f := f) (g := fun _ => 0) hra continuous_const
    (fun t ht => by
      simp [f,Param.len,ht.2,pos,max_eq_right (sub_nonpos.mpr ht.1.le),zero_pow hn])
  obtain ⟨i₂,e₂⟩ := Param.piece (f := f) (g := fun t => t^n) (le_max_left a h)
    (continuous_id.pow n) (fun t ht => by
      have ht' := (le_max_iff.mp ht.2).resolve_left ht.1.not_ge
      simp [f,Param.len,ht.1.not_ge,min_eq_right ht',max_eq_right (hra.trans ht.1.le)])
  obtain ⟨i₃,e₃⟩ := Param.piece (f := f) (g := fun _ => h^n) (max_le ha.2 hh)
    continuous_const (fun t ht => by
      obtain ⟨hta,hth⟩ := max_lt_iff.mp ht.1
      simp [f,Param.len,hta.not_ge,min_eq_left hth.le,max_eq_right hrh])
  refine ⟨((i₀.trans i₁).trans i₂).trans i₃,?_⟩
  rw [← integral_add_adjacent_intervals ((i₀.trans i₁).trans i₂) i₃,
    ← integral_add_adjacent_intervals (i₀.trans i₁) i₂,
    ← integral_add_adjacent_intervals i₀ i₁,e₀,e₁,e₂,e₃,
    integral_comp_sub_left (fun t => t^n) r,sub_zero,integral_pow,integral_pow,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  simp

theorem moments (ha : a ∈ unit) (hr : 0 ≤ r) (hrh : r ≤ h) (hh : h ≤ 1) :
    IntervalIntegrable (Param.len a r h) volume 0 1 ∧
    IntervalIntegrable (fun t => Param.len a r h t ^ 2) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, Param.len a r h t) = length r h a ∧
    (∫ t in (0:ℝ)..1, Param.len a r h t ^ 2)/2 = halfsq r h a := by
  rcases le_total a r with har|hra
  · have hi := (Param.moment ha.1 har hrh hh 1).1
    simp only [pow_one] at hi
    refine ⟨hi,(Param.moment ha.1 har hrh hh 2).1,?_,?_⟩
    · rw [Param.firstMoment ha.1 har hrh hh,length,ite_eq_right (har.trans hrh).not_gt]
      rfl
    · rw [Param.secondMoment ha.1 har hrh hh,halfsq,ite_eq_right (har.trans hrh).not_gt,
        pos,max_eq_left (sub_nonneg.mpr har),max_eq_left har]
      rfl
  obtain ⟨hi,he⟩ := early_moment ha hr hra hrh hh 1 one_ne_zero
  obtain ⟨hi',he'⟩ := early_moment ha hr hra hrh hh 2 (by decide)
  simp only [pow_one] at hi he
  refine ⟨hi,hi',?_,?_⟩
  · rw [he,length]
    push_cast
    split
    · rw [max_eq_left (by order : h ≤ a)]; ring
    · rw [max_eq_right (by order : a ≤ h)]; ring
  · rw [he',halfsq,pos,max_eq_right (sub_nonpos.mpr hra),max_eq_right hra]
    push_cast
    split
    · rw [max_eq_left (by order : h ≤ a)]; ring
    · rw [max_eq_right (by order : a ≤ h)]; ring

theorem C₁_eq (hl : 0 < l) (hu : l < 1) (ha : a ∈ Ioo (0:ℝ) 1) (_hx : 0 ≤ x) :
    C₁ l a x = cost (exp (-l)) a ((affine l a).r x) ((affine l a).h x) := by
  let p := affine l a
  have hp := Linear.bellman hl hu ha
  have hr : 0 ≤ p.r x := (RaisedCheck.length_unit _ _).1
  have hh : p.h x ≤ 1 := (RaisedCheck.length_unit _ _).2
  have hrh : p.r x ≤ p.h x := intervalIntegral.integral_mono_on zero_le_one
    (cut_int hp.mono x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (cut_int hp.spent x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (fun s hs => ind_le (fun h => (hp.order s hs).trans_lt h))
  obtain ⟨_,_,he,he'⟩ := moments (Ioo_subset_Icc_self ha) hr hrh hh
  have hlen : p.totalLength x = Param.len a (p.r x) (p.h x) := rfl
  unfold C₁
  dsimp only
  rw [hlen,he,mul_div_assoc,he']
  rfl


private theorem len_mono {A R H t : ℝ} (haA : a ≤ A) (hr : 0 ≤ r) (hRr : R ≤ r) (hHh : H ≤ h)
    (ht : t ∈ unit) : Param.len A R H t ≤ Param.len a r h t := by
  unfold Param.len
  by_cases ha : t ≤ a
  · rw [ite_eq_left ha,ite_eq_left (ha.trans haA)]
    exact max_le_max (sub_le_sub hRr le_rfl) le_rfl
  rw [ite_eq_right ha]
  split
  · exact max_le ((sub_le_self R ht.1).trans (hRr.trans (le_max_left _ _)))
      (hr.trans (le_max_left _ _))
  exact max_le_max hRr (min_le_min hHh le_rfl)

private theorem len_mem {t : ℝ} (hr : 0 ≤ r) (hrh : r ≤ h) (hh : h ≤ 1) (ht : t ∈ unit) :
    Param.len a r h t ∈ unit := by
  unfold Param.len
  split
  · exact ⟨le_max_right _ _,max_le ((sub_le_self r ht.1).trans (hrh.trans hh)) zero_le_one⟩
  exact ⟨hr.trans (le_max_left _ _),max_le (hrh.trans hh) ((min_le_right _ _).trans ht.2)⟩

private def price (q x : ℝ) := 0.72*q - x + (1-q)/2*x^2

private theorem price_le {Q y : ℝ} (hq : 0 ≤ q) (hqQ : q ≤ Q) (hx : x ∈ unit)
    (hy : y ∈ unit) (hyx : y ≤ x) : price q x ≤ price Q y := by
  have hc : 0 ≤ 2-(1-q)*(x+y) := by
    linarith only [hx.2,hy.2,mul_nonneg hq (add_nonneg hx.1 hy.1)]
  have he : 0 ≤ 0.72-y^2/2 := by linarith only [pow_le_pow_left₀ hy.1 hy.2 2]
  unfold price
  linarith only [mul_nonneg (sub_nonneg.mpr hyx) hc,mul_nonneg (sub_nonneg.mpr hqQ) he]

private theorem as_price (q : ℝ) (ha : a ∈ unit) (hr : 0 ≤ r) (hrh : r ≤ h) (hh : h ≤ 1) :
    IntervalIntegrable (fun t => price q (Param.len a r h t)) volume 0 1 ∧
    cost q a r h = ∫ t in (0:ℝ)..1, price q (Param.len a r h t) := by
  obtain ⟨hi,hi',he,he'⟩ := moments ha hr hrh hh
  refine ⟨(intervalIntegrable_const.sub hi).add (hi'.const_mul _),?_⟩
  unfold price
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hi) (hi'.const_mul _),
    intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,smul_eq_mul,he,div_mul_eq_mul_div,mul_div_assoc,he']
  simp [cost]

theorem cost_mono {Q A R H : ℝ} (hq : 0 ≤ q) (hqQ : q ≤ Q) (ha : a ∈ unit)
    (hA : A ∈ unit) (haA : a ≤ A) (hr : 0 ≤ r) (hrh : r ≤ h) (hh : h ≤ 1)
    (hR : 0 ≤ R) (hRH : R ≤ H) (hH : H ≤ 1) (hRr : R ≤ r) (hHh : H ≤ h) :
    cost q a r h ≤ cost Q A R H := by
  obtain ⟨hi,he⟩ := as_price q ha hr hrh hh
  obtain ⟨hi',he'⟩ := as_price Q hA hR hRH hH
  rw [he,he']
  exact intervalIntegral.integral_mono_on zero_le_one hi hi' fun _ ht =>
    price_le hq hqQ (len_mem hr hrh hh ht) (len_mem hR hRH hH ht) (len_mono haA hr hRr hHh ht)

end Sharp.Fixed.CheckMoment

