module

public import ProphetSecretary.Proofs.Windows.StripCharge
public import ProphetSecretary.Proofs.Windows.StripRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Time interpolation of a single change of slope in Z. Integrating a
nonnegative chord error over its full support gives the bound weighted
by the square of the breakpoint. Integrating a linear upper bound only
over the actual price interval gives the alternative for short tails. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.Strip.TimeHinge
open StripDP

def part (z t v : ℝ) := max 0 (t*v-z)
def gap (z b h u v : ℝ) :=
  line u (part z b v) (part z h v) - part z (line u b h) v
def error (z b h u y : ℝ) := ∫ v in y..1, gap z b h u v

variable {z b h t u y l r : ℝ}

private theorem cont (z t : ℝ) : Continuous (part z t) :=
  continuous_const.max ((continuous_const.mul continuous_id').sub continuous_const)

private theorem ig (z b h u l r : ℝ) : IntervalIntegrable (gap z b h u) volume l r :=
  (((cont z b).const_mul (1-u) |>.add ((cont z h).const_mul u)).sub
    (cont z (line u b h))).intervalIntegrable _ _

theorem nonneg (hu : u ∈ Icc (0:ℝ) 1) (v : ℝ) : 0 ≤ gap z b h u v := by
  unfold gap part line
  rw [sub_nonneg]
  refine max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (le_max_left _ _))
    (mul_nonneg hu.1 (le_max_left _ _))) ?_
  linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (b*v-z)) (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left (le_max_right 0 (h*v-z)) hu.1]

theorem short (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hb : b ≤ h) :
    error z b h u y ≤ u*(1-u)*(h-b)*((1-y^2)/2) := by
  let c := u*(1-u)*(h-b)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sub_nonneg.mpr hb)
  have hi := intervalIntegral.integral_mono_on hy.2 (ig z b h u y 1)
    (continuous_id'.const_mul c |>.intervalIntegrable y 1)
  have he : (∫ v in y..(1:ℝ), c*v) = c*((1-y^2)/2) := by
    rw [intervalIntegral.integral_const_mul,integral_id,one_pow]
  refine le_trans (hi ?_) he.le
  intro v hv
  have hv' := hy.1.trans hv.1
  unfold gap part line
  rcases le_total 0 (b*v-z) with hl|hl
  · have hh := hl.trans (sub_le_sub (mul_le_mul_of_nonneg_right hb hv') le_rfl)
    rw [max_eq_right hl,max_eq_right hh]
    have := mul_nonneg hc hv'
    unfold c at *
    linarith only [this, le_max_right 0 (((1-u)*b+u*h)*v-z)]
  rw [max_eq_left hl]
  rcases le_total (h*v-z) 0 with hh|hh
  · rw [max_eq_left hh]
    linarith only [mul_nonneg hc hv',le_max_left 0 (((1-u)*b+u*h)*v-z)]
  rw [max_eq_right hh]
  have hw := le_max_right 0 (((1-u)*b+u*h)*v-z)
  unfold c
  linarith only [mul_le_mul_of_nonneg_left hw hu.1,
    mul_le_mul_of_nonneg_left (le_max_left 0 (((1-u)*b+u*h)*v-z)) (sub_nonneg.mpr hu.2)]

private theorem part_int (ht : 0 < t) (hl : l*t ≤ z) (hr : z ≤ r*t) :
    (∫ v in l..r, part z t v) = t*r^2/2 - z*r + z^2/(2*t) := by
  have h₀ := (le_div_iff₀ ht).mpr hl
  have h₁ := (div_le_iff₀ ht).mpr hr
  have he : EqOn (part z t) (fun _ => 0) (uIcc l (z/t)) := by
    rw [uIcc_of_le h₀]
    intro v hv
    exact max_eq_left (sub_nonpos.mpr (by rw [mul_comm]; exact (le_div_iff₀ ht).mp hv.2))
  have hf : EqOn (part z t) (fun v => t*v-z) (uIcc (z/t) r) := by
    rw [uIcc_of_le h₁]
    intro v hv
    exact max_eq_right (sub_nonneg.mpr (by rw [mul_comm]; exact (div_le_iff₀ ht).mp hv.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals
        ((cont z t).intervalIntegrable l (z/t)) ((cont z t).intervalIntegrable (z/t) r),
      intervalIntegral.integral_congr he, intervalIntegral.integral_congr hf,
      intervalIntegral.integral_sub ((continuous_id'.const_mul t).intervalIntegrable _ _)
        intervalIntegrable_const,intervalIntegral.integral_const_mul,integral_id,
      intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem full (hb : 0 < b) (ht : b ≤ t) (hh : t ≤ h) (he : t = line u b h)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hz : l*h ≤ z) (hz' : z ≤ r*b) :
    (∫ v in l..r, gap z b h u v) = (t-b)*(h-t)*z^2/(2*b*t*h) := by
  have ht' := hb.trans_le ht
  have hh' := ht'.trans_le hh
  have hl' := (mul_le_mul_of_nonneg_left hh hl).trans hz
  have hr' := hz'.trans (mul_le_mul_of_nonneg_left ht hr)
  have hi : IntervalIntegrable (part z b) volume l r := (cont z b).intervalIntegrable l r
  have hj : IntervalIntegrable (part z h) volume l r := (cont z h).intervalIntegrable l r
  unfold gap line
  change (∫ v in l..r, ((1-u)*part z b v+u*part z h v) - part z (line u b h) v) = _
  rw [← he, intervalIntegral.integral_sub ((hi.const_mul _).add (hj.const_mul _))
      ((cont z t).intervalIntegrable _ _), intervalIntegral.integral_add
      (hi.const_mul _) (hj.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      part_int hb ((mul_le_mul_of_nonneg_left ht hl).trans hl') hz',
      part_int hh' hz (hr'.trans (mul_le_mul_of_nonneg_left hh hr)),
      part_int ht' hl' hr']
  field_simp
  rw [he]
  unfold line
  ring

theorem error_nonneg (hu : u ∈ Icc (0:ℝ) 1) (hy : y ≤ 1) :
    0 ≤ error z b h u y :=
  intervalIntegral.integral_nonneg hy (fun v _ => nonneg hu v)

/-- Every breakpoint in [y*h,b] contributes the full amount. This
equality permits retaining negative jumps in this range. -/
theorem active (hb : 0 < b) (ht : b ≤ t) (hh : t ≤ h) (he : t = line u b h)
    (hy : 0 ≤ y) (hz : y*h ≤ z) (hz' : z ≤ b) :
    error z b h u y = (t-b)*(h-t)*z^2/(2*b*t*h) :=
  full hb ht hh he hy zero_le_one hz (by simpa using hz')

theorem weighted (hb : 0 < b) (ht : b ≤ t) (hh : t ≤ h) (he : t = line u b h)
    (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    error z b h u y ≤ (t-b)*(h-t)*z^2/(2*b*t*h) := by
  let r := max 1 (z/b)
  have hr : 1 ≤ r := le_max_left _ _
  have hr' : z ≤ r*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  rw [← full hb ht hh he le_rfl (zero_le_one.trans hr) (by simpa using hz) hr']
  exact intervalIntegral.integral_mono_interval hy.1 hy.2 hr
    (Filter.Eventually.of_forall (fun v => nonneg hu v)) (ig _ _ _ _ _ _)

theorem outside (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (hb' : b ≤ h) (hz : z ≤ y*b ∨ h ≤ z) :
    error z b h u y = 0 := by
  have he : EqOn (gap z b h u) (fun _ => 0) (uIcc y 1) := by
    rw [uIcc_of_le hy.2]
    intro v hv
    have hv' := hy.1.trans hv.1
    have h₀ := mul_nonneg hu.1 (sub_nonneg.mpr hb')
    have h₁ := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hb')
    have hm : b ≤ line u b h := by unfold line; linarith only [h₀]
    have hn : line u b h ≤ h := by unfold line; linarith only [h₁]
    unfold gap part
    rcases hz with hz|hz
    · have h₃ : z ≤ b*v := by rw [mul_comm]; exact hz.trans (mul_le_mul_of_nonneg_right hv.1 hb)
      have h₄ := h₃.trans (mul_le_mul_of_nonneg_right hm hv')
      have h₅ := h₄.trans (mul_le_mul_of_nonneg_right hn hv')
      rw [max_eq_right (sub_nonneg.mpr h₃),max_eq_right (sub_nonneg.mpr h₄),
        max_eq_right (sub_nonneg.mpr h₅)]
      unfold line
      ring
    · have h₃ := (mul_le_of_le_one_right (hb.trans hb') hv.2).trans hz
      have h₄ := (mul_le_mul_of_nonneg_right hn hv').trans h₃
      have h₅ := (mul_le_mul_of_nonneg_right hm hv').trans h₄
      rw [max_eq_left (sub_nonpos.mpr h₃),max_eq_left (sub_nonpos.mpr h₄),
        max_eq_left (sub_nonpos.mpr h₅)]
      simp [line]
  rw [error, intervalIntegral.integral_congr he]
  simp

variable {ι : Type} {I : Finset ι} {d Z : ι → ℝ} {a : Test} {x : ℝ}

/-- In a representation of Z by affine pieces, the constant and linear
terms have zero chord error. Only changes of slope remain. -/
theorem expand (ha : a.valid) (hb : b ∈ unit) (hh : h ∈ unit)
    (ht : t ∈ unit) (hx : x ∈ unit) (he : t = line u b h)
    {c m : ℝ} (repr : ∀ w ∈ unit,
      a.p.Z w = c+m*w + ∑ i ∈ I, d i * max 0 (w-Z i)) :
    line u (Grid.J a b x) (Grid.J a h x) - Grid.J a t x =
      ∑ i ∈ I, d i * error (Z i) b h u (1-x) := by
  have hv := Grid.one_sub hx
  have ht' {s : ℝ} (hs : s ∈ unit) :
      IntervalIntegrable (fun v => a.p.Z (s*v)) volume (1-x) 1 :=
    (((Grid.Valid.mk ha).Z_mul hs).mono (by
      rw [uIcc_of_le hv.2]
      exact Icc_subset_Icc hv.1 le_rfl)).intervalIntegrable
  have hi (i : ι) (_ : i ∈ I) :
      IntervalIntegrable (fun v => d i * gap (Z i) b h u v) volume (1-x) 1 :=
    (ig _ _ _ _ _ _).const_mul _
  simp only [Grid.J,line,error,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((ht' hb).const_mul _) ((ht' hh).const_mul _),
    ← intervalIntegral.integral_sub (((ht' hb).const_mul _).add ((ht' hh).const_mul _))
      (ht' ht),← intervalIntegral.integral_finsetSum hi]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hv.2]
  intro v hv'
  have h₀ : v ∈ unit := ⟨hv.1.trans hv'.1,hv'.2⟩
  dsimp only
  rw [repr _ (Grid.mul_unit hb h₀),repr _ (Grid.mul_unit hh h₀),
    repr _ (Grid.mul_unit ht h₀),he]
  simp only [gap,part,line,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp only [mul_left_comm (1-u) (d _),mul_left_comm u (d _)]
  ring

def possible (b h y z : ℝ) := y*b < z ∧ z < h
def certain (b h y z : ℝ) := y*h ≤ z ∧ z ≤ b

open Classical in
def potential (b h y z d : ℝ) :=
  if possible b h y z then max 0 d else 0

open Classical in
def moment (b h y z d : ℝ) :=
  (potential b h y z d + if certain b h y z then min 0 d else 0)*z^2

theorem short_sum (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (hh : b ≤ h) :
    (∑ i ∈ I, d i * error (Z i) b h u y) ≤
      (∑ i ∈ I, potential b h y (Z i) (d i)) * (u*(1-u)*(h-b)*((1-y^2)/2)) := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold potential
  split
  · exact (mul_le_mul_of_nonneg_right (le_max_right 0 (d i))
      (error_nonneg hu hy.2)).trans (mul_le_mul_of_nonneg_left (short hu hy hh)
        (le_max_left _ _))
  next ho =>
    have hf : Z i ≤ y*b ∨ h ≤ Z i := by unfold possible at ho; grind
    rw [outside hu hy hb hh hf,zero_mul,mul_zero]

theorem weighted_sum (hb : 0 < b) (ht : b ≤ t) (hh : t ≤ h) (he : t = line u b h)
    (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : ∀ i ∈ I, 0 ≤ Z i) :
    (∑ i ∈ I, d i * error (Z i) b h u y) ≤
      (∑ i ∈ I, moment b h y (Z i) (d i)) * ((t-b)*(h-t)/(2*b*t*h)) := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hf : d i * error (Z i) b h u y ≤
      potential b h y (Z i) (d i) * ((t-b)*(h-t)*Z i^2/(2*b*t*h)) +
      (min 0 (d i)) * error (Z i) b h u y := by
    unfold potential
    split
    · have hpos := mul_le_mul_of_nonneg_left (weighted hb ht hh he hu hy (hz i hi))
        (le_max_left 0 (d i))
      have hsum := congrArg (fun q => q * error (Z i) b h u y) (max_add_min 0 (d i))
      linarith only [hpos,hsum]
    next ho =>
      have hout : Z i ≤ y*b ∨ h ≤ Z i := by unfold possible at ho; grind
      simp [outside hu hy hb.le (ht.trans hh) hout]
  refine hf.trans ?_
  unfold moment
  split
  next hact =>
    rw [active hb ht hh he hy.1 hact.1 hact.2]
    exact le_of_eq (by ring)
  next =>
    have hneg := mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 (d i))
      (error_nonneg (z:=Z i) (b:=b) (h:=h) hu hy.2)
    exact (add_le_of_nonpos_right hneg).trans_eq (by ring)

open WeightsMesh

def jump (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => q 0
  | i+1 => q (i+1)-q i

private theorem decompose {f : Fn} {q : ℕ → ℝ} (hm : 0 < a.m)
    (hs : ∀ i < a.m, ∀ w ∈ Icc (a.t i) (a.t (i+1)),
      f w = f (a.t i) + (w - a.t i)*q i) (hx : x ∈ unit) :
    f x = f 0 + ∑ i ∈ Finset.range a.m, jump q i * max 0 (x-a.t i) := by
  have hn := node_mono hm
  have aux (k : ℕ) (hk : k < a.m) (w : ℝ) :
      f (a.t k) + (w-a.t k)*q k =
      f 0 + ∑ i ∈ Finset.range (k+1), jump q i * (w-a.t i) := by
    induction k with
    | zero => simp [jump,node_zero,mul_comm]
    | succ k ih =>
      rw [Finset.sum_range_succ,← add_assoc,← ih (by omega),jump,
        hs k (by omega) _ (right_mem_Icc.mpr (hn.monotone (Nat.le_succ k)))]
      ring
  obtain ⟨k,hk,hx',_⟩ := cell hm hx
  rw [hs k hk x hx',aux k hk,← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_eq_zero (s:=Finset.Ico (k+1) a.m) (by
      intro i hi
      rw [max_eq_left (sub_nonpos.mpr (hx'.2.trans
        (hn.monotone (Finset.mem_Ico.mp hi).1))),mul_zero]),add_zero]
  refine congrArg (f 0 + ·) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [max_eq_right (sub_nonneg.mpr ((hn.monotone (Nat.le_of_lt_succ
    (Finset.mem_range.mp hi))).trans hx'.1))]

def indices := (Finset.range 4000).disjSum (Finset.range 22)
def knot : ℕ ⊕ ℕ → ℝ := Sum.elim (fun i => (i:ℝ)/4000) (fun j => (j:ℝ)/22)
def changeAt (p : Input) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (jump (scaled p.weight)) (jump (fun j => 22*(scaled p.charge (j+1)-scaled p.charge j)))

theorem price_error (p : Input) (row : Row) (mesh : (p.full row).valid)
    (hb : b ∈ unit) (hh : h ∈ unit) (ht : t ∈ unit) (hx : x ∈ unit) (he : t = line u b h) :
    line u (Grid.J (p.full row) b x) (Grid.J (p.full row) h x) - Grid.J (p.full row) t x =
      ∑ i ∈ indices, changeAt p i * error (knot i) b h u (1-x) := by
  apply expand mesh hb hh ht hx he (c:=p.weights.H 0 + p.weights.ℓ 0) (m:=0)
  intro w hw
  have h₀ := decompose (f:=(p.test row).p.H) (q:=scaled p.weight)
    (p.size row) (fun _ hi _ hw => (p.shape row).H (p.size row) hi hw) hw
  have hm : 0 < (chargeGrid (p.test row)).m := by change 0 < 22; decide
  have h₁ := decompose (f:=(p.test row).p.ℓ)
    (q:=fun j => 22*(scaled p.charge (j+1)-scaled p.charge j)) hm
    (fun j hj w hw => by
      rw [(p.shape row).ell.at_node hm hj hw,p.ell,p.ell,
        show (chargeGrid (p.test row)).m = 22 from rfl, Nat.cast_ofNat]) hw
  change (p.test row).p.H w + (p.test row).p.ℓ w = _
  rw [h₀,h₁,indices,Finset.sum_disjSum,zero_mul,add_zero,add_add_add_comm]
  norm_num only [Input.test,chargeGrid,Test.t,knot,changeAt,Sum.elim_inl,Sum.elim_inr,
    Nat.cast_ofNat]

theorem knot_nonneg (i) : 0 ≤ knot i := by
  cases i <;> simp only [knot, Sum.elim_inl, Sum.elim_inr] <;> positivity

private theorem first_knot (i) (hi : 0 < knot i) : 1/4000 ≤ knot i := by
  cases i with
  | inl i =>
    have hp : (0:ℝ) < i := by simpa [knot] using hi
    have hn : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i from Nat.cast_pos.mp hp)
    change 1/4000 ≤ (i:ℝ)/4000
    linarith
  | inr i =>
    have hp : (0:ℝ) < i := by simpa [knot] using hi
    have hn : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i from Nat.cast_pos.mp hp)
    change 1/4000 ≤ (i:ℝ)/22
    linarith

/-- At the origin, the first nonzero breakpoint is at least 1/4000.
The short-tail bound then implies the weighted estimate with denominator
(1/4000)^3 instead of b^3. -/
theorem origin (p : Input) (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hh : 1/4000 ≤ h) :
    (∑ i ∈ indices, changeAt p i * error (knot i) 0 h u y) ≤
      (∑ i ∈ indices, moment 0 h y (knot i) (changeAt p i)) *
        (u*(1-u)*h^2/(2*(1/4000)^3)) := by
  classical
  have hp : 0 ≤ h := by linarith
  have hu' := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  refine (short_sum hu hy le_rfl hp).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul,sub_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn := knot_nonneg i
  rcases hn.eq_or_lt with he|hz
  · simp [← he,moment,potential,possible]
  have hm : ¬ certain 0 h y (knot i) := fun h => hz.not_ge h.2
  rw [moment, ite_eq_right hm,add_zero,mul_assoc (potential _ _ _ _ _)]
  have hs : 0 ≤ potential 0 h y (knot i) (changeAt p i) := by
    unfold potential
    split
    · exact le_max_left _ _
    · exact le_rfl
  apply mul_le_mul_of_nonneg_left _ hs
  have hk := mul_le_mul hh (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4000)
    (first_knot i hz) 2) (sq_nonneg _) hp
  have hw := mul_le_mul_of_nonneg_left hk (mul_nonneg hu' hp)
  rw [← mul_div_assoc (knot i^2)]
  apply (le_div_iff₀ (by norm_num)).mpr
  linarith only [hw, mul_nonneg (mul_nonneg hu' hp) (sq_nonneg y)]

open StripChord
def tick (i : ℕ) := (i:ℝ)/4000
def sq (a h : ℕ) := (h-a)^2/4

/-- Either inequality suffices. Here b and h are inclusive, d and p
are the nonnegative integer bounds from the signed prefix tables. -/
def costOK (a h j d p δ : ℕ) := decide
  (d*sq a h ≤ δ*(3872000*(max 1 a)^3) ∨
    p*j*(2000-j)*sq a h ≤ δ*(8000000000*(h-a)))

private theorem width {a i n : ℕ} (hi : a ≤ i) (hn : i ≤ n) :
    (tick i - tick a)*(tick n - tick i) ≤ (sq a n:ℝ)/4000^2 := by
  have hl : (i-a)*(n-i) ≤ sq a n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have he : n-a = (i-a)+(n-i) := by omega
    rw [he]
    generalize i-a = x
    generalize n-i = y
    have hw : (x:ℤ)*y*4 ≤ (x+y:ℤ)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast hw
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hl
  push_cast [Nat.cast_sub hi,Nat.cast_sub hn] at hh
  unfold tick
  linarith only [hh]

private theorem first_bound {a n i : ℕ} {p : Input} {D : ℝ} (hd : 0 ≤ D)
    (ha : a ≤ i) (hi : i ≤ n) (han : a < n)
    (he : tick i = line u (tick a) (tick n)) (hu : u ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1)
    (hd' : (∑ k ∈ indices, moment (tick a) (tick n) y (knot k) (changeAt p k)) ≤ D) :
    (∑ k ∈ indices, changeAt p k * error (knot k) (tick a) (tick n) u y) ≤
      D * (((sq a n:ℝ)/4000^2)/(2*(tick (max 1 a))^3)) := by
  have hw := width ha hi
  have ht : tick a ≤ tick i := div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)
  have hh : tick i ≤ tick n := div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num)
  have hnum := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hh)
  rcases Nat.eq_zero_or_pos a with rfl|ha'
  · have hn : 1/4000 ≤ tick n :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ n from han)) (by norm_num)
    have h₀ : tick 0 = 0 := by simp [tick]
    rw [h₀] at hd' he hw ⊢
    have hu' := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
    rw [he,line] at hw
    have he' : u*(1-u)*tick n^2 ≤ (sq 0 n:ℝ)/4000^2 := by linarith only [hw]
    refine (origin p hu hy hn).trans ((mul_le_mul_of_nonneg_right hd' (by positivity)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hd
    rw [max_eq_left (by decide : (0:ℕ) ≤ 1), show tick 1 = 1/4000 by simp [tick]]
    exact div_le_div_of_nonneg_right he' (by norm_num)
  have hp : 0 < tick a := div_pos (by exact_mod_cast ha') (by norm_num)
  have hq := hp.trans_le ht
  have hr := hq.trans_le hh
  refine (weighted_sum hp ht hh he hu hy (fun k _ => knot_nonneg k)).trans
    ((mul_le_mul_of_nonneg_right hd' (by positivity)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hd
  rw [max_eq_right ha']
  have hc : tick a * tick a ≤ tick i * tick n :=
    mul_le_mul ht (ht.trans hh) hp.le hq.le
  have hb : 2*tick a^3 ≤ 2*tick a*tick i*tick n := by
    linarith only [mul_le_mul_of_nonneg_left hc hp.le]
  exact (div_le_div_of_nonneg_right hw (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hb)

/-- The two sums are the outstanding obligations for the prefix-table
reader. δ is the proposed time surcharge in billionths. -/
theorem surcharge {p : Input} {row : Row} (mesh : (p.full row).valid)
    {a i n j D P δ : ℕ} (ha : a ≤ i) (hi : i ≤ n) (han : a < n)
    (hn : n < 4000) (hj : j ≤ 1000)
    (he : tick i = line u (tick a) (tick n)) (hu : u ∈ Icc (0:ℝ) 1)
    (hd : (∑ k ∈ indices, moment (tick a) (tick n) (1-j/1000) (knot k) (changeAt p k)) ≤
      (D:ℝ)/(S*4000^2*22^2))
    (hp : (∑ k ∈ indices, potential (tick a) (tick n) (1-j/1000) (knot k) (changeAt p k)) ≤
      (P:ℝ)/S) (ok : costOK a n j D P δ = true) :
    line u (Grid.J (p.full row) (tick a) (j/1000)) (Grid.J (p.full row) (tick n) (j/1000))
      - Grid.J (p.full row) (tick i) (j/1000) ≤ (δ:ℝ)/S := by
  have H (k : ℕ) (hk : k ≤ n) : tick k ∈ unit := ⟨by unfold tick; positivity,
    (div_le_one (by norm_num : (0:ℝ) < 4000)).mpr (by exact_mod_cast hk.trans hn.le)⟩
  have hx : (j:ℝ)/1000 ∈ unit := ⟨by positivity,
    (div_le_one (by norm_num)).mpr (by exact_mod_cast hj)⟩
  have hy := Grid.one_sub hx
  have hS := S_pos
  rw [price_error p row mesh (H a han.le) (H n le_rfl) (H i hi) hx he]
  rcases of_decide_eq_true ok with hk|hk
  · refine (first_bound (by positivity) ha hi han he hu hy hd).trans ?_
    have h₀ : (0:ℝ) < ↑(max 1 a) := Nat.cast_pos.mpr (by omega)
    have hq := (Nat.cast_le (α:=ℝ)).mpr hk
    push_cast at hq
    unfold tick
    field_simp
    push_cast
    linarith only [hq]
  have hlt : tick a < tick n := div_lt_div_of_pos_right (by exact_mod_cast han) (by norm_num)
  have hu' := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have hy' := sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2 (n:=2))
  have he' : u*(1-u)*(tick n-tick a) ≤ ((sq a n:ℝ)/4000^2)/(tick n-tick a) := by
    apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
    have hw := width ha hi
    rw [he,line] at hw
    linarith only [hw]
  refine (short_sum hu hy (H a han.le).1 hlt.le).trans ?_
  refine (mul_le_mul_of_nonneg_right hp (mul_nonneg
    (mul_nonneg hu' (sub_nonneg.mpr hlt.le)) (by positivity))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (by positivity))
    (by positivity)).trans ?_
  have hq := (Nat.cast_le (α:=ℝ)).mpr hk
  push_cast [Nat.cast_sub han.le, Nat.cast_sub (show j ≤ 2000 by omega)] at hq
  have ht := sub_pos.mpr hlt
  field_simp
  unfold tick
  linarith only [hq]

end Sharp.Windows.Strip.TimeHinge
