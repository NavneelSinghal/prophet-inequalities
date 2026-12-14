module

public import ProphetSecretary.Proofs.Fixed.RaisedCheckLoss
public import ProphetSecretary.Proofs.Fixed.CentralMoments
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.RaisedCheck
open Loss
variable {l a z G d B x k s : ℝ} {ν : Law} {p : Schedule} {φ : Fn}


/-! Reverse sweep through a finite partition of the mark interval,
as in verification/fixed/raised.cpp, Box::cell and Trial::check.
Each step uses the benefit accumulated strictly to its right.
The lower bound added afterwards allows both truncation and rounding.
All checks involve only the affine plan and scalar parameters. -/

open Central
variable {y b : ℝ} {t : Tangent}

private theorem length_mono (hp : Bellman (affine l a) l (fun x => 1-l*x)) (hxy : x ≤ y) (u : ℝ) :
    (affine l a).totalLength x u ≤ (affine l a).totalLength y u := by
  have hc {f : Fn} (hf : MonotoneOn f unit) :
      (∫ t in (0:ℝ)..1, ind (f t < x)) ≤ ∫ t in (0:ℝ)..1, ind (f t < y) := by
    have hz : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
    have ho : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
    exact intervalIntegral.integral_mono_on zero_le_one (cut_int hf x hz ho zero_le_one)
      (cut_int hf y hz ho zero_le_one) (fun _ _ => ind_le fun ht => ht.trans_le hxy)
  unfold Schedule.totalLength
  split
  · exact max_le_max (sub_le_sub (hc hp.mono) le_rfl) le_rfl
  · exact max_le_max (hc hp.mono) (min_le_min (hc hp.spent) le_rfl)

private theorem as_integral (l a x : ℝ) :
    C₁ l a x = 0.72 * exp (-l) - ∫ u in (0:ℝ)..1,
      (affine l a).totalLength x u - (success l / 2) * ((affine l a).totalLength x u)^2 := by
  rw [intervalIntegral.integral_sub (length_int _ _) ((square_int _ _).const_mul _),
    intervalIntegral.integral_const_mul]
  unfold C₁
  ring

private theorem C₁_anti (h : Bellman (affine l a) l (fun x => 1-l*x)) : Antitone (C₁ l a) := by
  intro x y he
  rw [as_integral,as_integral]
  refine sub_le_sub_left (intervalIntegral.integral_mono_on zero_le_one
    ((length_int _ _).sub ((square_int _ _).const_mul _))
    ((length_int _ _).sub ((square_int _ _).const_mul _)) ?_) _
  intro u hu
  let L := fun t => (affine l a).totalLength t u
  have hx : L x ∈ unit := length_mem _ _ hu
  have hy : L y ∈ unit := length_mem _ _ hu
  have hl : success l ≤ 1 := sub_le_self _ (exp_pos _).le
  have hh : 0 ≤ 2 - success l * (L x + L y) := by
    linarith only [hx.2,hy.2,mul_le_of_le_one_left (add_nonneg hx.1 hy.1) hl]
  change L x - success l / 2 * (L x)^2 ≤ L y - success l / 2 * (L y)^2
  have hxy : L x ≤ L y := length_mono h he u
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hh]


private theorem credit_anti (h : Antitone (C₁ l a)) (hz : reference l a z) :
    Antitone (credit l a z) := by
  intro u v huv
  have he := min_le_min huv (le_refl z)
  have hh : 0 ≤ ∫ x in min u z..min v z, C₁ l a x :=
    intervalIntegral.integral_nonneg he fun _ hx =>
      hz.2.1.ge.trans (h (hx.2.trans (min_le_right _ _)))
  unfold credit
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable : IntervalIntegrable (C₁ l a) volume (min u z) (min v z))
    (h.intervalIntegrable : IntervalIntegrable (C₁ l a) volume (min v z) z)
  linarith only [hh,ha]

def gain (l a z k y : ℝ) :=
  if y ≤ z then C₁ l a y / success k else 0

private theorem next_credit (h : Antitone (C₁ l a)) (hz : reference l a z)
    (hk : 0 < success k) (hxy : x ≤ y) :
    credit l a z y / success k + (y-x)*gain l a z k y ≤ credit l a z x / success k := by
  unfold gain
  split
  case isFalse =>
    rw [mul_zero,add_zero]
    exact div_le_div_of_nonneg_right (credit_anti h hz hxy) hk.le
  case isTrue hy =>
    unfold credit
    rw [min_eq_left hy,min_eq_left (hxy.trans hy),← mul_div_assoc,← add_div]
    refine div_le_div_of_nonneg_right ?_ hk.le
    have hc := intervalIntegral.integral_mono_on hxy
      (intervalIntegrable_const (c:=C₁ l a y)) (h.intervalIntegrable : IntervalIntegrable (C₁ l a) volume x y)
      (fun _ hu => h hu.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hc
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable : IntervalIntegrable (C₁ l a) volume x y) (h.intervalIntegrable : IntervalIntegrable (C₁ l a) volume y z)
    linarith only [hc,hh]

/-- A proof by finite recursion on the cells in a trial. The two
indices are the next mark endpoint and its certified credit. -/
inductive Sweep (l a z G k : ℝ) (t : Tangent) : ℝ → ℝ → Prop
  | last (c : Cell) (b' : ℝ) (endpt : c.hi = 1)
      (width : c.lo ≤ c.hi) (bounds : c.Valid l a z)
      (check : 0.000001 ≤ t.line l a (cap l a z) G k true c.lo + 0 - debit c l a k)
      (add : b' ≤ 0 + (c.hi-c.lo)*gain l a z k c.hi) :
      Sweep l a z G k t c.lo b'
  | step (c : Cell) (b b' : ℝ)
      (tail : Sweep l a z G k t c.hi b)
      (width : c.lo ≤ c.hi) (bounds : c.Valid l a z)
      (check : 0.000001 ≤ t.line l a (cap l a z) G k true c.lo + b - debit c l a k)
      (add : b' ≤ b + (c.hi-c.lo)*gain l a z k c.hi) :
      Sweep l a z G k t c.lo b'

/-- The debt at a mark can use only the credit of cells to its right. -/
private theorem sound (h : Data l a z p φ) (hz : reference l a z) (ha : 1/2 ≤ a)
    (hk : k ∈ Ioc 0 l) (ht : Monotone (t.line l a (cap l a z) G k true))
    (hs : Sweep l a z G k t y b) :
    b ≤ credit l a z y / success k ∧
      ∀ x ∈ Icc y 1, 0.000001 ≤ t.line l a (cap l a z) G k true x +
        credit l a z x / success k - p.L l k x - p.pair l 1 x := by
  have he := C₁_anti h.affine_bellman
  have hp : 0 < success k := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hk.1))
  induction hs with
  | last c b' hend hw hc hcheck hadd =>
    have h₀ (x : ℝ) : 0 ≤ credit l a z x / success k :=
      div_nonneg (intervalIntegral.integral_nonneg (min_le_right _ _) fun _ hx =>
        hz.2.1.ge.trans (he hx.2)) hp.le
    refine ⟨hadd.trans ((add_le_add (h₀ c.hi) le_rfl).trans (next_credit he hz hp hw)),?_⟩
    intro x hx
    have hd := loss_bound h hz ha hk hc ⟨hx.1,hx.2.trans_eq hend.symm⟩
    linarith only [hcheck,ht hx.1,h₀ x,hd]
  | step c b b' _ hw hc hcheck hadd ih =>
    refine ⟨hadd.trans ((add_le_add ih.1 le_rfl).trans (next_credit he hz hp hw)),?_⟩
    intro x hx
    rcases le_total x c.hi with h'|h'
    · have h₁ := ht hx.1
      have h₂ := ih.1.trans (div_le_div_of_nonneg_right (credit_anti he hz h') hp.le)
      have hd := loss_bound h hz ha hk hc ⟨hx.1,h'⟩
      linarith only [hcheck,h₁,h₂,hd]
    exact ih.2 x ⟨h',hx.2⟩

def Checks := ∀ (l a z G : ℝ), centralRange l a → reference l a z → scale l a z G →
    ∀ k ∈ Ioc 0 l,
    ∃ t : Tangent, t.valid l a k ∧ Monotone (t.line l a (cap l a z) G k true) ∧
      ∃ b, Sweep l a z G k t 0 b

theorem reduction (hc : Checks) : Central.Comparison := by
  intro l a z G hr hz hs k hk
  obtain ⟨t,hv,ht,_,hsw⟩ := hc l a z G hr hz hs k hk
  refine ⟨t,hv,ht,?_⟩
  intro ν p hν
  obtain ⟨_,h⟩ := data hr hz hs hν
  exact (sound h hz (by linarith only [hr.2.1]) hk ht hsw).2

end Sharp.Fixed.RaisedCheck
